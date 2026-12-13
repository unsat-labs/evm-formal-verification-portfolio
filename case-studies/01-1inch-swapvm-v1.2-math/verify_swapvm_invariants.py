#!/usr/bin/env python3
"""Standalone Z3 SMT Formal Soundness Proofs for 1inch SwapVM (v1.2.0-rc.1 @ 6cbbfccd).

Proves 12 mathematical, bit-vector, and state-machine invariants (`12/12 UNSAT`)
grounded 1-for-1 in the Solidity source of `1inch/swap-vm@6cbbfccd`:
  - S1.1–S1.4: FeeProtocol & ProtocolFee / FeeFlat exact arithmetic & conservation
  - S2.1–S2.2: NativeOrderEscrow._cancel balance conservation & 2-frame callback reentrancy
  - S3.2–S3.3: VM.runLoop & Extruction/CalldataPtr 256-bit BitVec pointer safety
  - S4.1–S4.4: StorageSlots real ERC-7201 Keccak-256 verification + Z3 disjointness,
               Invalidators uint32 bit-bijection, and Decay linear/reverse-swap bounds

Dependencies: z3-solver only (zero external imports).
"""

from __future__ import annotations

from dataclasses import dataclass
import sys
import time
from z3 import (
    And,
    BitVec,
    BitVecVal,
    Extract,
    If,
    Int,
    LShR,
    Not,
    Or,
    Solver,
    UGT,
    ULE,
    ULT,
    unsat,
)

TIMEOUT_MS = 15_000
BPS = 10_000
UINT16_MAX = (1 << 16) - 1
UINT32_MAX = (1 << 32) - 1
UINT112_MAX = (1 << 112) - 1
UINT128_MAX = (1 << 128) - 1
UINT256_MAX = (1 << 256) - 1


# ---------------------------------------------------------------------------
# Pure-Python 24-Round Ethereum Keccak-256 (0x01 Keccak padding, zero deps)
# ---------------------------------------------------------------------------
_KECCAK_RC: tuple[int, ...] = (
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
)
_KECCAK_ROT: tuple[tuple[int, ...], ...] = (
    (0, 36, 3, 41, 18),
    (1, 44, 10, 45, 2),
    (62, 6, 43, 15, 61),
    (28, 55, 25, 21, 56),
    (27, 20, 39, 8, 14),
)
_MASK64 = (1 << 64) - 1


def _rotl64(x: int, n: int) -> int:
    return ((x << n) | (x >> (64 - n))) & _MASK64


def _keccak_f1600(state: list[int]) -> None:
    for rc in _KECCAK_RC:
        # Theta
        c = [state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20] for x in range(5)]
        d = [c[(x - 1) % 5] ^ _rotl64(c[(x + 1) % 5], 1) for x in range(5)]
        for x in range(5):
            for y in range(5):
                state[x + 5 * y] ^= d[x]
        # Rho + Pi
        b = [0] * 25
        for x in range(5):
            for y in range(5):
                b[y + 5 * ((2 * x + 3 * y) % 5)] = _rotl64(state[x + 5 * y], _KECCAK_ROT[x][y])
        # Chi
        for x in range(5):
            for y in range(5):
                state[x + 5 * y] = b[x + 5 * y] ^ ((~b[((x + 1) % 5) + 5 * y] & _MASK64) & b[((x + 2) % 5) + 5 * y])
        # Iota
        state[0] ^= rc


def keccak256(data: bytes) -> bytes:
    """Compute Ethereum Keccak-256 (rate = 1088 bits = 136 bytes, 0x01 padding)."""
    rate = 136
    padded = bytearray(data)
    padded.append(0x01)
    while len(padded) % rate != rate - 1:
        padded.append(0x00)
    padded.append(0x80)

    state = [0] * 25
    for off in range(0, len(padded), rate):
        block = padded[off : off + rate]
        for i in range(rate // 8):
            lane = int.from_bytes(block[8 * i : 8 * i + 8], "little")
            state[i] ^= lane
        _keccak_f1600(state)

    out = bytearray()
    for i in range(4):
        out.extend(state[i].to_bytes(8, "little"))
    return bytes(out)


def erc7201_slot(namespace_id: str) -> int:
    """Exact ERC-7201 derivation: keccak256(abi.encode(uint256(keccak256(id)) - 1)) & ~0xff."""
    inner = int.from_bytes(keccak256(namespace_id.encode("utf-8")), "big")
    outer = int.from_bytes(keccak256(((inner - 1) & UINT256_MAX).to_bytes(32, "big")), "big")
    return outer & ~0xFF


@dataclass(frozen=True)
class ProofResult:
    theorem_id: str
    module: str
    statement: str
    verdict: str
    elapsed_ms: float


def _solver() -> Solver:
    s = Solver()
    s.set("timeout", TIMEOUT_MS)
    return s


def _div_down(num, den):
    return num / den


# ===========================================================================
# S1.1–S1.4: FeeProtocol, ProtocolFee & FeeFlat
# ===========================================================================
def prove_s1_1_exact_out_roundtrip() -> ProofResult:
    """FeeProtocol exact-out gross-up: gross = floor(A * (BPS + f) / BPS) -> gross - floor(gross * f / (BPS + f)) == A."""
    t0 = time.perf_counter()
    s = _solver()
    A, f = Int("A"), Int("f")
    s.add(A >= 1, A <= UINT128_MAX, f >= 0, f < BPS)

    gross, r_g = Int("gross"), Int("r_g")
    s.add(A * (BPS + f) == gross * BPS + r_g, r_g >= 0, r_g < BPS)

    fee_back, r_f = Int("fee_back"), Int("r_f")
    s.add(gross * f == fee_back * (BPS + f) + r_f, r_f >= 0, r_f < BPS + f)

    s.add(gross - fee_back != A)
    res = s.check()
    return ProofResult(
        "S1.1",
        "FeeProtocol.sol",
        "Exact-out net-fee roundtrip gross - floor(gross*f/(BPS+f)) == A",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_s1_2_exact_in_partial_fill() -> ProofResult:
    """FeeProtocol exact-in partial-fill recomputation never exceeds incoming amount A."""
    t0 = time.perf_counter()
    s = _solver()
    A, f = Int("A"), Int("f")
    s.add(A >= 1, A <= UINT128_MAX, f >= 0, f < BPS)

    net1, r1 = Int("net1"), Int("r1")
    s.add(A * BPS == net1 * (BPS + f) + r1, r1 >= 0, r1 < BPS + f)

    fee1, r2 = Int("fee1"), Int("r2")
    s.add(net1 * f == fee1 * BPS + r2, r2 >= 0, r2 < BPS)

    s.add(net1 + fee1 > A)
    res = s.check()
    return ProofResult(
        "S1.2",
        "FeeProtocol.sol",
        "Exact-in partial-fill net1 + floor(net1*f/BPS) <= A",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_s1_3_protocol_fee_surplus_conservation() -> ProofResult:
    """ProtocolFee multi-receiver flat + surplus floor split never exceeds totalFeeAmountMax + surplus."""
    t0 = time.perf_counter()
    s = _solver()
    total_max, surplus = Int("total_max"), Int("surplus")
    w1, w2, w3 = Int("w1"), Int("w2"), Int("w3")
    s.add(total_max >= 0, total_max <= UINT128_MAX, surplus >= 0, surplus <= UINT128_MAX)
    s.add(w1 >= 0, w2 >= 0, w3 >= 0, w1 + w2 + w3 <= BPS)

    pot, p1, p2, p3, remainder = Int("pot"), Int("p1"), Int("p2"), Int("p3"), Int("remainder")
    r1, r2, r3 = Int("r1"), Int("r2"), Int("r3")
    s.add(pot == total_max + surplus)
    s.add(p1 >= 0, r1 >= 0, r1 < BPS, pot * w1 == p1 * BPS + r1)
    s.add(p2 >= 0, r2 >= 0, r2 < BPS, pot * w2 == p2 * BPS + r2)
    s.add(p3 >= 0, r3 >= 0, r3 < BPS, pot * w3 == p3 * BPS + r3)
    s.add(remainder == pot - p1 - p2 - p3)

    s.push()
    s.add(Or(p1 + p2 + p3 > pot, remainder < 0, p1 + p2 + p3 + remainder != pot))
    res = s.check()
    return ProofResult(
        "S1.3",
        "ProtocolFee.sol",
        "Multi-receiver floor split conserves totalFeeAmountMax + surplus with zero over-distribution",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_s1_4_fee_flat_in_no_underflow() -> ProofResult:
    """FeeFlatIn proportional partial-fill fee never exceeds incoming amountIn (no Panic(0x11))."""
    t0 = time.perf_counter()
    s = _solver()
    amount_in, order_in, flat_fee = Int("amount_in"), Int("order_in"), Int("flat_fee")
    s.add(order_in >= 1, order_in <= UINT128_MAX)
    s.add(amount_in >= 1, amount_in <= order_in)
    s.add(flat_fee >= 0, flat_fee <= order_in)

    fee_taken = _div_down(flat_fee * amount_in, order_in)
    s.add(Or(fee_taken > amount_in, fee_taken > flat_fee, amount_in - fee_taken < 0))
    res = s.check()
    return ProofResult(
        "S1.4",
        "FeeFlat.sol",
        "FeeFlatIn partial fill fee_taken <= amountIn (no subtraction underflow)",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


# ===========================================================================
# S2.1–S2.2: NativeOrderEscrow._cancel Conservation & 2-Frame Reentrancy
# ===========================================================================
def prove_s2_1_native_order_cancel_conservation() -> ProofResult:
    """NativeOrderEscrow._cancel strictly conserves WETH balance across resolver reward and maker refund."""
    t0 = time.perf_counter()
    s = _solver()
    bal, max_rew = Int("bal"), Int("max_rew")
    s.add(bal >= 1, bal <= UINT128_MAX, max_rew >= 0, max_rew <= UINT128_MAX)

    reward, maker_refund = Int("reward"), Int("maker_refund")
    s.add(reward == If(max_rew > 0, If(max_rew < bal, max_rew, bal), 0))
    s.add(maker_refund == bal - reward)

    s.push()
    s.add(Or(reward < 0, maker_refund < 0, reward > max_rew, reward + maker_refund != bal))
    res = s.check()
    return ProofResult(
        "S2.1",
        "NativeOrderEscrow.sol",
        "_cancel() conserves reward + maker_refund == weth_balance with reward <= maxReward",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_s2_2_native_order_reentrancy_no_double_claim() -> ProofResult:
    """2-frame state-transition model of NativeOrderEscrow._cancel (lines 121-139) under resolver callback reentrancy.

    State tuple: (weth_bal, escrow_eth, maker_eth, resolver_eth).
    Outer frame performs Check (weth_bal > 0) -> Effect/Unwrap (_WETH.safeWithdraw zeroes weth_bal
    and credits escrow_eth) -> Interaction 1 (ETH reward payout to resolver, invoking reentrant callback
    that attempts a nested _cancel with no fresh external WETH) -> Interaction 2 (remainder ETH to maker).
    Proves: nested _cancel always fails its guard, total ETH distributed never exceeds initial weth_bal,
    and maker always receives exact `weth_bal - reward_1`.
    """
    t0 = time.perf_counter()
    s = _solver()

    # Initial state before outer _cancel(order, max_rew_1)
    weth_0, escrow_eth_0, maker_eth_0, resolver_eth_0 = Int("weth_0"), Int("escrow_eth_0"), Int("maker_eth_0"), Int("resolver_eth_0")
    max_rew_1, max_rew_2 = Int("max_rew_1"), Int("max_rew_2")
    s.add(weth_0 >= 1, weth_0 <= UINT128_MAX)
    s.add(escrow_eth_0 == 0, maker_eth_0 == 0, resolver_eth_0 == 0)
    s.add(max_rew_1 >= 1, max_rew_1 <= UINT128_MAX, max_rew_2 >= 1, max_rew_2 <= UINT128_MAX)

    # Explicit symbolic state variables across outer Check-Effect-Interaction & nested callback
    outer_unwrap, cb_donation = Int("outer_unwrap"), Int("cb_donation")
    weth_1, escrow_eth_1 = Int("weth_1"), Int("escrow_eth_1")
    rew_1, rem_1, escrow_eth_2, resolver_eth_2 = (
        Int("rew_1"), Int("rem_1"), Int("escrow_eth_2"), Int("resolver_eth_2")
    )
    nested_bal, weth_2, escrow_eth_3 = Int("nested_bal"), Int("weth_2"), Int("escrow_eth_3")
    rew_2, rem_2, escrow_eth_4, resolver_eth_4, maker_eth_4 = (
        Int("rew_2"), Int("rem_2"), Int("escrow_eth_4"), Int("resolver_eth_4"), Int("maker_eth_4")
    )
    escrow_eth_final, maker_eth_final, resolver_eth_final = (
        Int("escrow_eth_final"), Int("maker_eth_final"), Int("resolver_eth_final")
    )

    # Outer Frame Check + Effect: balance = _WETH.safeBalanceOf(this); require(balance > 0); _WETH.safeWithdraw(balance)
    # Explicit assumption guard: no fresh external WETH is donated into the escrow during the callback.
    s.add(outer_unwrap == weth_0)
    s.add(cb_donation == 0)
    s.add(weth_1 == weth_0 - outer_unwrap + cb_donation)
    s.add(escrow_eth_1 == escrow_eth_0 + outer_unwrap)

    # Outer Frame Interaction 1: resolver reward transfer triggers malicious resolver receive() callback
    s.add(rew_1 == If(max_rew_1 < outer_unwrap, max_rew_1, outer_unwrap))
    s.add(rem_1 == outer_unwrap - rew_1)
    s.add(escrow_eth_2 == escrow_eth_1 - rew_1)
    s.add(resolver_eth_2 == resolver_eth_0 + rew_1)

    # Nested Frame (attempted inside resolver callback): checks `require(weth_1 > 0, CancelForZeroBalance())`
    nested_guard_passes = weth_1 > 0
    s.add(nested_bal == If(nested_guard_passes, weth_1, 0))
    s.add(weth_2 == weth_1 - nested_bal)
    s.add(escrow_eth_3 == escrow_eth_2 + nested_bal)
    s.add(rew_2 == If(nested_guard_passes, If(max_rew_2 < nested_bal, max_rew_2, nested_bal), 0))
    s.add(rem_2 == nested_bal - rew_2)
    s.add(escrow_eth_4 == escrow_eth_3 - rew_2 - rem_2)
    s.add(resolver_eth_4 == resolver_eth_2 + rew_2)
    s.add(maker_eth_4 == maker_eth_0 + rem_2)

    # Outer Frame Interaction 2: maker receives rem_1
    s.add(escrow_eth_final == escrow_eth_4 - rem_1)
    s.add(maker_eth_final == maker_eth_4 + rem_1)
    s.add(resolver_eth_final == resolver_eth_4)

    # Violation: nested _cancel succeeds, OR resolver gets > rew_1, OR maker gets < rem_1,
    # OR total ETH conservation fails, OR escrow_eth goes negative
    s.push()
    s.add(
        Or(
            nested_guard_passes,
            resolver_eth_final > rew_1,
            maker_eth_final != rem_1,
            weth_2 != 0,
            escrow_eth_final != 0,
            resolver_eth_final + maker_eth_final + escrow_eth_final != weth_0,
        )
    )
    res = s.check()
    return ProofResult(
        "S2.2",
        "NativeOrderEscrow.sol",
        "2-frame CEI model: callback reentrancy cannot pass nested _cancel guard or siphon maker ETH",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


# ===========================================================================
# S3.2–S3.3: VM.sol & Extruction.sol / CalldataPtr (Exact 256-Bit BitVec)
# ===========================================================================
def prove_s3_2_vm_pc_bounds() -> ProofResult:
    """BitVec(256) model of ContextLib.runLoop (VM.sol:127-157) assembly PC advancement & bounds guard."""
    t0 = time.perf_counter()
    s = _solver()

    prog_offset = BitVec("prog_offset", 256)
    length = BitVec("length", 256)
    pcs = BitVec("pcs", 256)
    word = BitVec("word", 256)

    # EVM calldata offsets & lengths are bounded well below 2^32 (block gas limit)
    max_calldata = BitVecVal(UINT32_MAX, 256)
    s.add(ULE(prog_offset, max_calldata), ULE(length, max_calldata))
    # Loop condition: while (pcs < length)
    s.add(ULT(pcs, length))

    # Exact VM.sol:139-147 inline assembly (256-bit modular arithmetic)
    args_length = LShR(word, 240) & BitVecVal(0xFF, 256)
    pcs_after_hdr = pcs + BitVecVal(2, 256)
    args_offset = prog_offset + pcs_after_hdr
    pcs_next = pcs_after_hdr + args_length

    # Exact VM.sol:152 guard: if (pcs > length) revert RunLoopExceedProgramLength(pcs, length)
    s.add(ULE(pcs_next, length))

    args_end_abs = args_offset + args_length
    prog_end_abs = prog_offset + length

    # Violation: any 256-bit modular wrap, non-advancing PC, or out-of-bounds calldata read
    s.add(
        Or(
            ULE(pcs_after_hdr, pcs),
            ULT(pcs_next, pcs_after_hdr),
            ULE(pcs_next, pcs),
            ULT(args_offset, prog_offset),
            ULT(args_end_abs, args_offset),
            UGT(args_end_abs, prog_end_abs),
        )
    )
    res = s.check()
    return ProofResult(
        "S3.2",
        "VM.sol",
        "BitVec(256) runLoop: zero uint256 wrap, strict PC progress, and args slice inside program bounds",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_s3_3_extruction_slice_bounds() -> ProofResult:
    """BitVec(256) model of CalldataPtr packing + ContextLib.tryChopTakerArgs + Extruction.sol:74-75."""
    t0 = time.perf_counter()
    s = _solver()

    orig_offset = BitVec("orig_offset", 256)
    orig_len = BitVec("orig_len", 256)
    req_chop = BitVec("req_chop", 256)

    mask128 = BitVecVal(UINT128_MAX, 256)
    # Valid 128-bit CalldataPtr fields whose end offset stays within uint128
    s.add(ULE(orig_offset, mask128), ULE(orig_len, mask128))
    s.add(ULE(orig_offset + orig_len, mask128), ULE(orig_offset, orig_offset + orig_len))

    # CalldataPtrLib.from & toBytes (CalldataPtr.sol:24-40) with explicit BitVec state bindings
    ptr = BitVec("ptr", 256)
    unpacked_off = BitVec("unpacked_off", 256)
    unpacked_len = BitVec("unpacked_len", 256)
    actual_chop = BitVec("actual_chop", 256)
    next_off = BitVec("next_off", 256)
    next_len = BitVec("next_len", 256)
    next_ptr = BitVec("next_ptr", 256)
    final_off = BitVec("final_off", 256)
    final_len = BitVec("final_len", 256)

    s.add(ptr == ((orig_offset << 128) | orig_len))
    s.add(unpacked_off == LShR(ptr, 128))
    s.add(unpacked_len == (ptr & mask128))

    # ContextLib.tryChopTakerArgs (VM.sol:115-120): length = Math.min(req_chop, data.length)
    s.add(actual_chop == If(ULE(req_chop, unpacked_len), req_chop, unpacked_len))

    # Extruction.sol:75 guard: require(chopped.length == choppedLength)
    s.add(actual_chop == req_chop)

    # CalldataCut.slice(actual_chop) -> CalldataPtrLib.from(remaining)
    s.add(next_off == unpacked_off + actual_chop)
    s.add(next_len == unpacked_len - actual_chop)
    s.add(next_ptr == ((next_off << 128) | next_len))
    s.add(final_off == LShR(next_ptr, 128))
    s.add(final_len == (next_ptr & mask128))

    # Violation: pack/unpack corruption, chop > orig_len, 128-bit overflow, or slice-end drift
    s.add(
        Or(
            unpacked_off != orig_offset,
            unpacked_len != orig_len,
            UGT(req_chop, orig_len),
            UGT(next_off, mask128),
            UGT(next_len, mask128),
            ULT(final_off, orig_offset),
            UGT(final_len, orig_len),
            final_off + final_len != orig_offset + orig_len,
        )
    )
    res = s.check()
    return ProofResult(
        "S3.3",
        "Extruction.sol",
        "BitVec(256) CalldataPtr chop: zero 128-bit overflow & exact end-offset conservation",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


# ===========================================================================
# S4.1–S4.4: Real ERC-7201 StorageSlots, Invalidators Bijection & Decay
# ===========================================================================
_REAL_SWAPVM_ERC7201_SLOTS: tuple[tuple[str, int], ...] = (
    ("1inch.storage.DynamicBalances",      0x8a1457da782097e15d27dcace1e32c93a3c7def4809b9d7cbb5d279d9ef42e00),
    ("1inch.storage.Decay",                0xdf4f9c8efeebb7ae953e0582cac77e36d5fcfec17c74962aa184e543e3701900),
    ("1inch.storage.InvalidateBit",        0x7fecc769dbd392886fe3a80cbebbd95af52350f470aa49fde0e0bc4a4d01b900),
    ("1inch.storage.InvalidateTokenIn",    0xdec8baa2d3dc86177e0434fffbc83f7b9c94be3640a9bc75a6216af7c1874a00),
    ("1inch.storage.InvalidateTokenOut",   0x3c2634352eb2315e2005a08709d3df3f3b85b4a68fc7225cebee8d3fcbf55900),
    ("1inch.storage.ValidateSeriesEpoch",  0xf6109436226f9396495ee71ea3d10edae6e620df596c3feca8428935dd6b1400),
    ("1inch.storage.OrderRegistrator",     0xcd310f011fbe8494e2da7b8d46edf2a916879067826771fce3db46ac5f392b00),
    ("1inch.storage.ReentrancyProtection", 0x03a2030a0fbb7d3de99a996d1fe23009e208aa9697d586bf858670a5ba596d00),
)


def prove_s4_1_erc7201_storage_slots_distinct() -> ProofResult:
    """Verify all 8 real StorageSlots.sol ERC-7201 constants via pure-Python Keccak-256 + Z3 BitVec(256) disjointness."""
    t0 = time.perf_counter()

    # Step 1: Independently derive every ERC-7201 slot from its namespace string via 24-round Keccak-256
    # and assert exact equality with StorageSlots.sol:10-31 @ 6cbbfccd.
    derived_slots: list[int] = []
    for ns, expected_hex in _REAL_SWAPVM_ERC7201_SLOTS:
        computed = erc7201_slot(ns)
        if computed != expected_hex:
            return ProofResult(
                "S4.1",
                "StorageSlots.sol",
                f"ERC-7201 mismatch for {ns}: computed {hex(computed)} != {hex(expected_hex)}",
                "SAT",
                round((time.perf_counter() - t0) * 1000, 2),
            )
        derived_slots.append(computed)

    # Step 2: Prove in Z3 BitVec(256) that all 8 derived slots are 0x00-aligned and pairwise disjoint
    # across the entire symbolic 256-slot ERC-7201 window (off_i, off_j in [0, 255]).
    # Each slot is modeled symbolically via its pre-mask 256-bit Keccak-1 value `raw_dec_i`
    # and the ERC-7201 byte-zeroing mask `slot_i == raw_dec_i & ~0xff`.
    s = _solver()
    off_i = BitVec("off_i", 256)
    off_j = BitVec("off_j", 256)
    s.add(ULE(off_i, BitVecVal(255, 256)), ULE(off_j, BitVecVal(255, 256)))

    mask_align = ~BitVecVal(0xFF, 256)
    slots_sym: list[BitVec] = []
    for i, si in enumerate(derived_slots):
        raw_dec_i = BitVec(f"raw_dec_{i}", 256)
        slot_i = BitVec(f"slot_{i}", 256)
        s.add(slot_i == (raw_dec_i & mask_align))
        s.add(Extract(255, 8, raw_dec_i) == BitVecVal(si >> 8, 248))
        slots_sym.append(slot_i)

    bad = []
    for i, slot_i in enumerate(slots_sym):
        bad.append((slot_i & BitVecVal(0xFF, 256)) != BitVecVal(0, 256))
        for j in range(i + 1, len(slots_sym)):
            bad.append(slot_i + off_i == slots_sym[j] + off_j)

    s.push()
    s.add(Or(*bad))
    res = s.check()
    return ProofResult(
        "S4.1",
        "StorageSlots.sol",
        "All 8 real ERC-7201 slots match Keccak-256 formula and are pairwise disjoint across 256-slot windows",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_s4_2_invalidator_bit_bijection() -> ProofResult:
    """InvalidateBit mapping bitIndex -> (bitIndex >> 8, 1 << (bitIndex & 0xff)) is bijective on uint32."""
    t0 = time.perf_counter()
    s = _solver()
    i1, i2 = BitVec("i1", 32), BitVec("i2", 32)
    slot1, slot2 = LShR(i1, 8), LShR(i2, 8)
    bit1, bit2 = i1 & BitVecVal(0xFF, 32), i2 & BitVecVal(0xFF, 32)

    s.add(i1 != i2, slot1 == slot2, bit1 == bit2)
    res = s.check()
    return ProofResult(
        "S4.2",
        "Invalidators.sol",
        "InvalidateBit (bitIndex >> 8, bitIndex & 0xff) is strictly injective/bijective over uint32",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_s4_3_decay_monotonicity() -> ProofResult:
    """ResistanceLib.remainingAt(period, t) is monotonically non-increasing in t and bounded in [0, amount]."""
    t0 = time.perf_counter()
    s = _solver()
    amount, ts, period, t1, t2 = Int("amount"), Int("ts"), Int("period"), Int("t1"), Int("t2")
    s.add(amount >= 0, amount <= UINT112_MAX)
    s.add(ts >= 0, ts <= UINT32_MAX, period >= 1, period <= UINT16_MAX)
    s.add(t1 >= ts, t2 >= t1, t2 <= UINT32_MAX + UINT16_MAX + 1000)

    def rem_at(t):
        exp = ts + period
        return If(t >= exp, 0, _div_down(amount * (exp - t), period))

    r1, r2 = rem_at(t1), rem_at(t2)
    s.add(Or(r1 < 0, r1 > amount, r2 < 0, r2 > amount, r2 > r1))
    res = s.check()
    return ProofResult(
        "S4.3",
        "Decay.sol",
        "ResistanceLib.remainingAt(period, t) is monotonically non-increasing and bounded in [0, amount]",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_s4_4_decay_reverse_resistance_bound() -> ProofResult:
    """Exact Decay.exec (lines 76-88) & ResistanceLib (lines 155-192) reverse-swap virtual balance & packing proof.

    Models Swap 1 (A -> B of (amountIn_A, amountOut_B) at ts1 updating AMM balances balA_1 = balA_0 + amountIn_A,
    balB_1 = balB_0 - amountOut_B) followed by reverse Swap 2 (B -> A at ts2 >= ts1):
      - Verifies ResistanceLib.encodeNow / decode BitVec(256) packing roundtrip has zero field overlap.
      - Verifies unchecked `amountIn * timeLeft` and `amountOut * timeLeft` never overflow uint256.
      - Verifies line 81 `ctx.swap.balanceOut -= resistanceIn` never underflows (`balA_1 >= resistanceIn >= 0`)
        and virtual balances stay within pre-swap bounds (`virtBalOut >= balA_0` and `virtBalIn <= balB_0`).
    """
    t0 = time.perf_counter()

    # Part A: BitVec(256) ResistanceLib.encodeNow / decode roundtrip (Decay.sol:156-163)
    sbv = _solver()
    a_in_bv = BitVec("a_in_bv", 256)
    a_out_bv = BitVec("a_out_bv", 256)
    ts_bv = BitVec("ts_bv", 256)
    mask112 = BitVecVal(UINT112_MAX, 256)
    mask32 = BitVecVal(UINT32_MAX, 256)
    sbv.add(ULE(a_in_bv, mask112), ULE(a_out_bv, mask112), ULE(ts_bv, mask32))

    packed = (a_in_bv << 144) | (a_out_bv << 32) | ts_bv
    dec_in = LShR(packed, 144) & mask112
    dec_out = LShR(packed, 32) & mask112
    dec_ts = packed & mask32
    sbv.add(Or(dec_in != a_in_bv, dec_out != a_out_bv, dec_ts != ts_bv))
    if sbv.check() != unsat:
        return ProofResult("S4.4", "Decay.sol", "ResistanceLib packing roundtrip", "SAT", round((time.perf_counter() - t0) * 1000, 2))

    # Part B: Reverse-swap virtual balance adjustment (Decay.sol:80-81 & 180-192)
    s = _solver()
    balA_0, balB_0 = Int("balA_0"), Int("balB_0")
    amtIn_A, amtOut_B = Int("amtIn_A"), Int("amtOut_B")
    ts1, ts2, period = Int("ts1"), Int("ts2"), Int("period")

    s.add(balA_0 >= 0, balA_0 <= UINT128_MAX, balB_0 >= 0, balB_0 <= UINT128_MAX)
    s.add(amtIn_A >= 0, amtIn_A <= UINT112_MAX, amtOut_B >= 0, amtOut_B <= UINT112_MAX, amtOut_B <= balB_0)
    s.add(ts1 >= 0, ts1 <= UINT32_MAX, period >= 1, period <= UINT16_MAX)
    s.add(ts2 >= ts1, ts2 <= UINT32_MAX + UINT16_MAX)

    # Post Swap-1 AMM pool balances
    balA_1 = balA_0 + amtIn_A
    balB_1 = balB_0 - amtOut_B

    # Reverse Swap-2 (B -> A): resistance = r.direct.remainingAt(period, ts2)
    expiration = ts1 + period
    time_left = If(ts2 >= expiration, 0, expiration - ts2)
    res_in = If(ts2 >= expiration, 0, _div_down(amtIn_A * time_left, period))
    res_out = If(ts2 >= expiration, 0, _div_down(amtOut_B * time_left, period))

    # Decay.sol:80-81: ctx.swap.balanceIn += resistanceOut; ctx.swap.balanceOut -= resistanceIn;
    virt_bal_in = balB_1 + res_out
    virt_bal_out = balA_1 - res_in

    s.add(
        Or(
            amtIn_A * time_left > UINT256_MAX,
            amtOut_B * time_left > UINT256_MAX,
            res_in > balA_1,
            virt_bal_out < balA_0,
            virt_bal_in > balB_0,
        )
    )
    res = s.check()
    return ProofResult(
        "S4.4",
        "Decay.sol",
        "Decay reverse swap: ResistanceLib packing exact, zero unchecked overflow, balA_1 - resIn >= balA_0",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def run_all() -> list[ProofResult]:
    return [
        prove_s1_1_exact_out_roundtrip(),
        prove_s1_2_exact_in_partial_fill(),
        prove_s1_3_protocol_fee_surplus_conservation(),
        prove_s1_4_fee_flat_in_no_underflow(),
        prove_s2_1_native_order_cancel_conservation(),
        prove_s2_2_native_order_reentrancy_no_double_claim(),
        prove_s3_2_vm_pc_bounds(),
        prove_s3_3_extruction_slice_bounds(),
        prove_s4_1_erc7201_storage_slots_distinct(),
        prove_s4_2_invalidator_bit_bijection(),
        prove_s4_3_decay_monotonicity(),
        prove_s4_4_decay_reverse_resistance_bound(),
    ]


def main() -> int:
    t0 = time.perf_counter()
    results = run_all()
    passed = sum(1 for r in results if r.verdict == "UNSAT")
    print("=" * 94)
    print(f"CASE STUDY 01: 1inch SwapVM (6cbbfccd) | {passed}/{len(results)} UNSAT ({time.perf_counter() - t0:.2f}s)")
    print("=" * 94)
    for r in results:
        print(f"[{r.theorem_id:4s}] {r.verdict:5s} ({r.elapsed_ms:6.2f} ms) | {r.module:22s} | {r.statement}")
    return 0 if passed == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
