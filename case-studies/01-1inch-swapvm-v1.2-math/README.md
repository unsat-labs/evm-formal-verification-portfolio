# Case Study 01 — 1inch SwapVM (`v1.2.0-rc.1`) Post-`v1.0.2` Math, Escrow & VM Invariants

- **Repository:** [`1inch/swap-vm`](https://github.com/1inch/swap-vm)
- **Audited Commit:** `6cbbfccd2f6402af7be4b4b35b8ce8ac53daab33` (`version: 1.2.0-rc.1`)
- **Verification Engine:** Z3 SMT (`QF_NIA` + `QF_BV` + pure-Python 24-round Ethereum Keccak-256)
- **Result:** **12 / 12 `UNSAT` (Proven Sound)**

## Verified Invariant Matrix

| ID | Contract / Module | Formal Property Proven (`UNSAT` of Negation) |
|---|---|---|
| `S1.1` | `FeeProtocol.sol` | Exact-out gross-up fee roundtrip satisfies `gross - floor(gross * f / (BPS + f)) == A` for all bounded `A >= 1, 0 <= f < BPS`. |
| `S1.2` | `FeeProtocol.sol` | Partial-fill exact-in fee recomputation satisfies `net1 + floor(net1 * f / BPS) <= A` (no overcharge / underflow). |
| `S1.3` | `ProtocolFee.sol` | Multi-receiver flat + surplus floor split never exceeds `totalFeeAmountMax + surplus`. |
| `S1.4` | `FeeProtocol.sol` + `FeeFlat.sol` | `FeeFlatIn` partial-fill fee never exceeds incoming `amountIn` (zero `Panic(0x11)` underflow). |
| `S2.1` | `NativeOrderEscrow.sol` | `_cancel()` conserves exact WETH balance: `reward + maker_refund == weth_balance`, `reward <= maxReward`, zero underflow. |
| `S2.2` | `NativeOrderEscrow.sol` | 2-frame `(weth_bal, escrow_eth, maker_eth, resolver_eth)` CEI model: malicious KYC resolver callback reentrancy always fails the nested `_cancel` guard, preserves ETH conservation, and cannot siphon maker refund. |
| `S3.2` | `VM.sol` | `BitVec(256)` encoding of `ContextLib.runLoop` assembly (`lines 136–152`): zero `uint256` modular wrap-around, strict PC progress (`pcs_next > pcs`), and `args` slice strictly inside `[prog_offset, prog_offset + length]`. |
| `S3.3` | `Extruction.sol` + `CalldataPtr.sol` | `BitVec(256)` encoding of `CalldataPtr` `(offset << 128) | length` packing, `tryChopTakerArgs`, and `Extruction.sol:75` guard: zero 128-bit overflow and exact end-offset conservation (`final_off + final_len == orig_offset + orig_len`). |
| `S4.1` | `StorageSlots.sol` | Pure-Python 24-round Ethereum Keccak-256 verifies all 8 real ERC-7201 constants (`DynamicBalances`, `Decay`, `InvalidateBit`, `InvalidateTokenIn`, `InvalidateTokenOut`, `ValidateSeriesEpoch`, `OrderRegistrator`, `ReentrancyProtection`) match `keccak256(abi.encode(uint256(keccak256(id)) - 1)) & ~0xff` verbatim, and Z3 `BitVec(256)` proves all 8 namespaces are `0x00`-aligned and pairwise disjoint across symbolic 256-slot windows. |
| `S4.2` | `Invalidators.sol` | `InvalidateBit` mapping `bitIndex -> (bitIndex >> 8, 1 << (bitIndex & 0xff))` is strictly bijective across the full `uint32` domain. |
| `S4.3` | `Decay.sol` | `ResistanceLib.remainingAt(period, t)` is monotonically non-increasing in `t` and bounded within `[0, amount]`. |
| `S4.4` | `Decay.sol` | `ResistanceLib` `BitVec(256)` `(uint112, uint112, uint32)` packing is lossless, `unchecked` `amount * timeLeft` never overflows `uint256`, and reverse-swap `ctx.swap.balanceOut -= resistanceIn` never underflows (`virtBalOut >= balA_0`, `virtBalIn <= balB_0`). |

## Run Locally

```bash
python case-studies/01-1inch-swapvm-v1.2-math/verify_swapvm_invariants.py
```
