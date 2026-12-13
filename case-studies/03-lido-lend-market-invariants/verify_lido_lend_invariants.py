#!/usr/bin/env python3
"""Standalone Z3 SMT Formal Soundness Proofs for Lido Lend Markets (@ cfc464c).

Proves 10 mathematical & inductive state-machine invariants (`10/10 UNSAT`):
  - V1a, V2a, V2b: LidoLendERC4626 liquid-leg, last-withdrawer, and roundtrip safety
  - V3:            LidoLendVaultAdapter settlement cut rounding bound
  - E1a, E1b, E2:  ExitBook fee conservation, 3-fill share-burn ceiling, dust-lock freedom
  - B1, B2:        CircuitBreaker/Registry.setPauser inductive bijection & WstEthRateOracle
  - O1–O2:         TrailingAnchorOracleBase 100-year Taylor safety & re-anchor bounds

Dependencies: z3-solver only (zero external imports).
"""

from __future__ import annotations

from dataclasses import dataclass
import sys
import time
import z3

TIMEOUT_MS = 15_000
WAD = 10**18
YEAR = 365 * 86400
ORACLE_PRICE_SCALE = 10**36
VIRTUAL_SHARES = 10**6
VIRTUAL_ASSETS = 1
UINT40_MAX = (1 << 40) - 1
UINT104_MAX = (1 << 104) - 1
UINT128_MAX = (1 << 128) - 1
UINT256_MAX = (1 << 256) - 1
MAX_PRIORITY_FEE = 10**17
MAX_SERVICE_FEE = 25 * 10**16


@dataclass(frozen=True)
class ProofResult:
    theorem_id: str
    module: str
    statement: str
    verdict: str
    elapsed_ms: float


def _solver() -> z3.Solver:
    s = z3.Solver()
    s.set("timeout", TIMEOUT_MS)
    return s


def _div_down(a, b):
    return a / b


def _div_up(a, b):
    return (a + b - 1) / b


def _to_shares_down(assets, total_assets, total_shares):
    return _div_down(assets * (total_shares + VIRTUAL_SHARES), total_assets + VIRTUAL_ASSETS)


def _to_shares_up(assets, total_assets, total_shares):
    return _div_up(assets * (total_shares + VIRTUAL_SHARES), total_assets + VIRTUAL_ASSETS)


def _to_assets_down(shares, total_assets, total_shares):
    return _div_down(shares * (total_assets + VIRTUAL_ASSETS), total_shares + VIRTUAL_SHARES)


def _to_assets_up(shares, total_assets, total_shares):
    return _div_up(shares * (total_assets + VIRTUAL_ASSETS), total_shares + VIRTUAL_SHARES)


def _zmin(a, b):
    return z3.If(a <= b, a, b)


def _zmax(a, b):
    return z3.If(a >= b, a, b)


def prove_v1a_fallback_exit_liquid_leg() -> ProofResult:
    t0 = time.perf_counter()
    for off_pow in (1, 10**12):
        s = _solver()
        tot_assets, tot_supply, shares, liq = z3.Ints("tot_assets tot_supply shares liq")
        preview_redeem, rem_r = z3.Ints("preview_redeem rem_r")
        preview_withdraw, rem_w = z3.Ints("preview_withdraw rem_w")
        s.add(tot_assets >= 0, tot_assets <= UINT128_MAX)
        s.add(tot_supply >= 1, tot_supply <= UINT128_MAX)
        s.add(shares >= 1, shares <= tot_supply)
        s.add(liq >= 1, liq <= UINT128_MAX)
        # Explicit Euclidean floor_div for previewRedeem and ceil_div for previewWithdraw
        s.add(preview_redeem >= 0, rem_r >= 0, rem_r < tot_supply + off_pow)
        s.add(shares * (tot_assets + 1) == preview_redeem * (tot_supply + off_pow) + rem_r)
        s.add(preview_withdraw >= 0, rem_w >= 0, rem_w < tot_assets + 1)
        s.add(liq * (tot_supply + off_pow) + tot_assets == preview_withdraw * (tot_assets + 1) + rem_w)
        s.add(preview_redeem > liq)
        s.push()
        s.add(preview_withdraw > shares)
        res = s.check()
        if res != z3.unsat:
            return ProofResult("V1a", "LidoLendERC4626.sol", "fallbackExit liquid-leg safety", str(res).upper(), round((time.perf_counter() - t0) * 1000, 2))
    return ProofResult(
        "V1a",
        "LidoLendERC4626.sol",
        "fallbackExit: previewRedeem(shares) > liq ==> previewWithdraw(liq) <= shares (18-dec & 6-dec)",
        "UNSAT",
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_v2a_last_withdrawer_safety() -> ProofResult:
    t0 = time.perf_counter()
    for off_pow in (1, 10**12):
        s = _solver()
        S, Ss, M, V = z3.Ints("S Ss M V")
        tot_assets, r_ta = z3.Ints("tot_assets r_ta")
        redeem_assets, r_ra = z3.Ints("redeem_assets r_ra")
        withdrawn_shares, r_ws = z3.Ints("withdrawn_shares r_ws")
        s.add(S >= 1, S <= UINT128_MAX, Ss >= 1, Ss <= UINT128_MAX)
        s.add(M >= 1, M <= Ss, V >= 1, V <= UINT128_MAX)
        # Explicit Euclidean floor_div for toAssetsDown & previewRedeem, ceil_div for toSharesUp
        s.add(tot_assets >= 0, r_ta >= 0, r_ta < Ss + VIRTUAL_SHARES)
        s.add(M * (S + VIRTUAL_ASSETS) == tot_assets * (Ss + VIRTUAL_SHARES) + r_ta)
        s.add(redeem_assets >= 1, r_ra >= 0, r_ra < V + off_pow)
        s.add(V * (tot_assets + 1) == redeem_assets * (V + off_pow) + r_ra)
        s.add(withdrawn_shares >= 0, r_ws >= 0, r_ws < S + VIRTUAL_ASSETS)
        s.add(redeem_assets * (Ss + VIRTUAL_SHARES) + S == withdrawn_shares * (S + VIRTUAL_ASSETS) + r_ws)
        s.push()
        s.add(withdrawn_shares > M)
        res = s.check()
        if res != z3.unsat:
            return ProofResult("V2a", "LidoLendERC4626.sol", "Last-withdrawer safety", str(res).upper(), round((time.perf_counter() - t0) * 1000, 2))
    return ProofResult(
        "V2a",
        "LidoLendERC4626.sol",
        "Last withdrawer redeeming totalSupply never underflows _managedSupplyShares (18-dec & 6-dec)",
        "UNSAT",
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_v2b_deposit_redeem_no_profit() -> ProofResult:
    """Compositional 2-lemma proof: core supply never inflates totalAssets by > dep, and ERC-4626 roundtrip <= dep."""
    t0 = time.perf_counter()

    # Lemma 1: Core supply share accounting never increases vault's managed assets by more than `dep`
    s1 = _solver()
    S, Ss, M, dep = z3.Ints("S Ss M dep")
    s1.add(S >= 0, S <= UINT128_MAX, Ss >= 0, Ss <= UINT128_MAX, M >= 0, M <= Ss, dep >= 1, dep <= 10**27)
    tot0 = z3.If(M == 0, z3.IntVal(0), _to_assets_down(M, S, Ss))
    supplied_ss = _to_shares_down(dep, S, Ss)
    tot1 = _to_assets_down(M + supplied_ss, S + dep, Ss + supplied_ss)
    s1.add(tot1 > tot0 + dep)
    if s1.check() != z3.unsat:
        return ProofResult("V2b", "LidoLendERC4626.sol", "Deposit-redeem non-profitability (Lemma 1)", "SAT", round((time.perf_counter() - t0) * 1000, 2))

    # Lemma 2: Given tot1 <= tot0 + dep, ERC-4626 mint-then-redeem never returns > dep (18-dec & 6-dec)
    for off_pow in (1, 10**12):
        s2 = _solver()
        tot_a0, tot_a1, V, d = z3.Ints("tot_a0 tot_a1 V d")
        s2.add(tot_a0 >= 0, tot_a0 <= UINT128_MAX, V >= 0, V <= UINT128_MAX, d >= 1, d <= 10**27)
        s2.add(tot_a1 >= 0, tot_a1 <= tot_a0 + d)
        minted = _div_down(d * (V + off_pow), tot_a0 + 1)
        redeem_out = _div_down(minted * (tot_a1 + 1), V + minted + off_pow)
        s2.add(redeem_out > d)
        res = s2.check()
        if res != z3.unsat:
            return ProofResult("V2b", "LidoLendERC4626.sol", "Deposit-redeem non-profitability (Lemma 2)", str(res).upper(), round((time.perf_counter() - t0) * 1000, 2))

    return ProofResult(
        "V2b",
        "LidoLendERC4626.sol",
        "ERC-4626 deposit -> redeem roundtrip never yields free profit (2-lemma proof, 18-dec & 6-dec)",
        "UNSAT",
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_v3_vault_adapter_cut_rounding() -> ProofResult:
    t0 = time.perf_counter()
    s = _solver()
    B, Bs, price, cut_sh = z3.Ints("B Bs price cut_sh")
    s.add(B >= 1, B <= 10**26, Bs >= 1, Bs <= 10**32)
    s.add((B + 1) * VIRTUAL_SHARES <= 10 * (Bs + VIRTUAL_SHARES))
    s.add(price >= 10**35, price <= 2 * 10**36)
    s.add(cut_sh >= 1, cut_sh <= Bs)
    debt_canceled = _to_assets_up(cut_sh, B, Bs)
    cut_down = _to_assets_down(cut_sh, B, Bs)
    seized_coll = _div_down(cut_down * ORACLE_PRICE_SCALE, price)
    s.add(seized_coll >= 1)
    seized_val = _div_down(seized_coll * price, ORACLE_PRICE_SCALE)
    s.add(debt_canceled - seized_val > 3)
    res = s.check()
    return ProofResult(
        "V3",
        "LidoLendVaultAdapter.sol",
        "Settlement cut gap (debtCanceled - seizedOracleValue) <= 3 wei across WETH/wstETH range",
        "UNSAT" if res == z3.unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_e1a_exit_book_fee_conservation() -> ProofResult:
    t0 = time.perf_counter()
    s = _solver()
    fill_assets, start_r, end_r, svc_fee = z3.Ints("fill_assets start_r end_r svc_fee")
    ramp_start, ramp_end, elapsed = z3.Ints("ramp_start ramp_end elapsed")
    s.add(fill_assets >= 1, fill_assets <= UINT128_MAX)
    s.add(start_r >= 0, end_r >= start_r, end_r <= MAX_PRIORITY_FEE)
    s.add(svc_fee >= 0, svc_fee <= MAX_SERVICE_FEE)
    s.add(ramp_start >= 0, ramp_end >= ramp_start, ramp_end <= UINT40_MAX)
    s.add(elapsed >= 0, elapsed <= UINT40_MAX)

    rate, prio_fee, svc_cut, filler_rew, recv_assets = z3.Ints(
        "rate prio_fee svc_cut filler_rew recv_assets"
    )
    s.add(rate == z3.If(
        elapsed < ramp_start,
        start_r,
        z3.If(
            elapsed >= ramp_end,
            end_r,
            start_r + _div_down((end_r - start_r) * (elapsed - ramp_start), ramp_end - ramp_start),
        ),
    ))
    s.add(prio_fee == _div_down(fill_assets * rate, WAD))
    s.add(svc_cut == _div_down(prio_fee * svc_fee, WAD))
    s.add(filler_rew == prio_fee - svc_cut)
    s.add(recv_assets == fill_assets - prio_fee)

    s.push()
    s.add(
        z3.Or(
            rate < start_r,
            rate > end_r,
            prio_fee > fill_assets,
            svc_cut > prio_fee,
            filler_rew < 0,
            recv_assets < 0,
            recv_assets + filler_rew + svc_cut != fill_assets,
            (end_r - start_r) * (elapsed - ramp_start) > UINT256_MAX,
        )
    )
    res = s.check()
    return ProofResult(
        "E1a",
        "ExitBookLib.sol",
        "Fee split strictly conserves fillAssets with monotonic ramp rate and zero overflow/underflow",
        "UNSAT" if res == z3.unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_e1b_exit_book_3fill_share_burn_ceiling() -> ProofResult:
    t0 = time.perf_counter()
    s = _solver()
    A, M, f1, f2, f3 = z3.Ints("A M f1 f2 f3")
    s.add(A >= 3, A <= UINT128_MAX, M >= 1, M <= UINT128_MAX)
    s.add(f1 >= 1, f2 >= 1, f3 >= 1, f1 + f2 + f3 == A)
    cap1 = _div_up(M * f1, A)
    cap2 = _div_up(M * f2, A)
    cap3 = _div_up(M * f3, A)
    s.add(cap1 + cap2 + cap3 > M + 2)
    res = s.check()
    return ProofResult(
        "E1b",
        "ExitBookBase.sol",
        "Cumulative share-burn ceiling across K=3 partial fills never exceeds M + K - 1",
        "UNSAT" if res == z3.unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_e2_exit_book_no_dust_lock() -> ProofResult:
    """Formal partial-to-final fill transition proof for ExitBookBase.fillExitRequest (lines 265-287).

    Encodes the exact contract fill-eligibility predicate:
        valid_fill(fill, rem_assets, min_fill) :=
            fill >= 1 AND fill <= rem_assets AND NOT(fill < min_fill AND fill < rem_assets)
    and the per-fill ceiling share-burn cap:
        max_shares_for_fill(M, fill, A) := ceil(M * fill / A).

    Proves UNSAT that ANY valid strict partial fill `f1 < A` can ever leave a positive remainder
    `rem = A - f1` where the completing fill `f2 = rem` is rejected by `fillExitRequest`, fails to
    settle `f1 + f2 == A`, or collapses `max_shares_for_fill` to 0 (preventing non-zero share burn).
    """
    t0 = time.perf_counter()
    s = _solver()
    A, M, min_fill, f1 = z3.Ints("A M min_fill f1")
    s.add(A >= 2, A <= UINT128_MAX)
    s.add(M >= 1, M <= UINT128_MAX)
    s.add(min_fill >= 0, min_fill <= A)

    def valid_fill(fill, rem_assets, min_f):
        return z3.And(
            fill >= 1,
            fill <= rem_assets,
            z3.Not(z3.And(fill < min_f, fill < rem_assets)),
        )

    # First fill f1 is any valid strict partial fill of initial request A
    s.add(valid_fill(f1, A, min_fill), f1 < A)

    # State transition in _book.recordFill(id, f1) & completing fill f2 = rem
    rem, f2, max_shares_f2, r_ms = z3.Ints("rem f2 max_shares_f2 r_ms")
    s.add(rem == A - f1)
    s.add(f2 == rem)
    s.add(max_shares_f2 >= 0, r_ms >= 0, r_ms < A)
    s.add(M * f2 + A - 1 == max_shares_f2 * A + r_ms)

    # Violation: deadlocked remainder (rem <= 0, completing fill f2 rejected by ExitBookBase guards,
    # non-conserving sum f1 + f2 != A, or share-burn allowance collapsing to 0)
    s.push()
    s.add(
        z3.Or(
            rem <= 0,
            z3.Not(valid_fill(f2, rem, min_fill)),
            f1 + f2 != A,
            max_shares_f2 < 1,
        )
    )
    res = s.check()
    return ProofResult(
        "E2",
        "ExitBookBase.sol",
        "Partial-to-final fill transition: every valid partial fill leaves a fillable remainder with maxShareBurn >= 1",
        "UNSAT" if res == z3.unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_b1_circuit_breaker_registry_bijection() -> ProofResult:
    """Inductive proof of CircuitBreaker/Registry.setPauser swap-and-pop bijection (N=4, M=3)."""
    t0 = time.perf_counter()
    N, M = 4, 3

    def reg_inv(plen, arr, ob_idx, pauser_of, pcount):
        conds = [plen >= 0, plen <= N, arr[0] == 0]
        for i in range(1, N + 1):
            conds.append(z3.If(i <= plen, z3.And(arr[i] >= 1, arr[i] <= N), arr[i] == 0))
        for x in range(1, N + 1):
            conds.append(z3.And(pauser_of[x] >= 0, pauser_of[x] <= M))
            conds.append(z3.And(ob_idx[x] >= 0, ob_idx[x] <= plen))
            conds.append((pauser_of[x] != 0) == (ob_idx[x] > 0))
            for i in range(1, N + 1):
                conds.append(z3.Implies(ob_idx[x] == i, z3.And(i <= plen, arr[i] == x)))
                conds.append(z3.Implies(z3.And(i <= plen, arr[i] == x), ob_idx[x] == i))
        for p in range(1, M + 1):
            conds.append(pcount[p] == z3.Sum([z3.If(pauser_of[x] == p, 1, 0) for x in range(1, N + 1)]))
        return z3.And(conds)

    def sym_get(a, idx):
        r = a[0]
        for j in range(1, len(a)):
            r = z3.If(idx == j, a[j], r)
        return r

    def sym_set(a, idx, v):
        return [z3.If(idx == j, v, a[j]) for j in range(len(a))]

    s = _solver()
    plen = z3.Int("plen")
    arr = [z3.Int(f"arr_{i}") for i in range(N + 1)]
    ob_idx = [z3.Int(f"ob_{x}") for x in range(N + 1)]
    pauser_of = [z3.Int(f"pof_{x}") for x in range(N + 1)]
    pcount = [z3.Int(f"pc_{p}") for p in range(M + 1)]
    target_x, new_p = z3.Ints("target_x new_p")

    s.add(reg_inv(plen, arr, ob_idx, pauser_of, pcount))
    s.add(ob_idx[0] == 0, pauser_of[0] == 0, pcount[0] == 0)
    s.add(target_x >= 1, target_x <= N, new_p >= 0, new_p <= M)

    prev_p = sym_get(pauser_of, target_x)
    pauser_of2 = sym_set(pauser_of, target_x, new_p)

    plen1 = z3.If(prev_p != 0, plen, plen + 1)
    arr1 = [z3.If(z3.And(prev_p == 0, i == plen + 1), target_x, arr[i]) for i in range(N + 1)]
    ob1 = [z3.If(z3.And(prev_p == 0, x == target_x), plen + 1, ob_idx[x]) for x in range(N + 1)]
    pc1 = [z3.If(z3.And(prev_p != 0, p == prev_p), pcount[p] - 1, pcount[p]) for p in range(M + 1)]

    rem_idx = sym_get(ob1, target_x)
    last_x = sym_get(arr1, plen1)
    arr_pop = sym_set(sym_set(arr1, rem_idx, last_x), plen1, z3.IntVal(0))
    ob_pop = sym_set(sym_set(ob1, last_x, rem_idx), target_x, z3.IntVal(0))

    plen2 = z3.If(new_p != 0, plen1, plen1 - 1)
    arr2 = [z3.If(new_p != 0, arr1[i], arr_pop[i]) for i in range(N + 1)]
    ob2 = [z3.If(new_p != 0, ob1[x], ob_pop[x]) for x in range(N + 1)]
    pc2 = [z3.If(z3.And(new_p != 0, p == new_p), pc1[p] + 1, pc1[p]) for p in range(M + 1)]

    s.add(z3.Not(reg_inv(plen2, arr2, ob2, pauser_of2, pc2)))
    res = s.check()
    return ProofResult(
        "B1",
        "CircuitBreaker/Registry",
        "Inductive proof: setPauser preserves 1-based swap-and-pop bijection and pauser counts (N=4, M=3)",
        "UNSAT" if res == z3.unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_b2_wsteth_rate_oracle_monotonicity() -> ProofResult:
    t0 = time.perf_counter()
    s = _solver()
    eth1, eth2, sh = z3.Ints("eth1 eth2 sh")
    s.add(eth1 >= 1, eth2 >= eth1, eth2 <= 10**27, sh >= 1, sh <= 10**27)
    p1 = _div_down(ORACLE_PRICE_SCALE * eth1, sh)
    p2 = _div_down(ORACLE_PRICE_SCALE * eth2, sh)
    s.add(z3.Or(ORACLE_PRICE_SCALE * eth2 > UINT256_MAX, p2 < p1))
    res = s.check()
    return ProofResult(
        "B2",
        "WstEthRateOracle.sol",
        "1e36 scaling is monotonically non-decreasing in pooled ETH and uint256 overflow-free",
        "UNSAT" if res == z3.unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_o1_o2_trailing_anchor_oracle_bounds() -> ProofResult:
    """TrailingAnchorOracleBase 100-year Taylor overflow safety & re-anchor floor/ceiling invariants."""
    t0 = time.perf_counter()

    # Part A: 100-year wTaylorCompounded rise/fall overflow & non-underflow
    s1 = _solver()
    rate, elapsed, anchor = z3.Ints("rate elapsed anchor")
    s1.add(rate >= 0, rate <= WAD, elapsed >= 0, elapsed <= 100 * YEAR, anchor >= 1, anchor <= UINT104_MAX)
    x = _div_down(rate * elapsed, YEAR)
    second = _div_down(x * x, 2 * WAD)
    third = _div_down(second * x, 3 * WAD)
    c = x + second + third
    fall_rate = _div_down(c * WAD, WAD + c)
    fall_amt = _div_down(anchor * fall_rate, WAD)
    s1.add(
        z3.Or(
            rate * elapsed > UINT256_MAX,
            x * x > UINT256_MAX,
            second * x > UINT256_MAX,
            c > UINT256_MAX,
            fall_rate >= WAD,
            fall_amt > anchor,
        )
    )
    if s1.check() != z3.unsat:
        return ProofResult("O1-O2", "TrailingAnchorOracle.sol", "Taylor & re-anchor bounds", "SAT", round((time.perf_counter() - t0) * 1000, 2))

    # Part B: Re-anchor ceiling/floor/direction/non-zero invariant
    s2 = _solver()
    anchor2, base2, pending, cur_p = z3.Ints("anchor2 base2 pending cur_p")
    max_below, max_above = z3.Ints("max_below max_above")
    s2.add(anchor2 >= 1, anchor2 <= UINT104_MAX, base2 >= 1, base2 <= UINT104_MAX)
    s2.add(pending >= 1, pending <= UINT104_MAX, cur_p >= 1, cur_p <= UINT104_MAX)
    s2.add(max_below >= 0, max_below < WAD, max_above >= 0, max_above < WAD)
    s2.add(cur_p != anchor2, pending != anchor2, (pending > anchor2) == (cur_p > anchor2))
    floor_p = base2 - _div_down(base2 * max_below, WAD)
    ceil_p = base2 + _div_down(base2 * max_above, WAD)
    lowest = _zmin(floor_p, anchor2)
    highest = _zmax(ceil_p, anchor2)
    new_anchor = z3.If(
        pending > anchor2,
        _zmin(_zmin(pending, cur_p), highest),
        _zmax(_zmax(pending, cur_p), lowest),
    )
    s2.add(
        z3.Or(
            new_anchor == 0,
            z3.And(pending > anchor2, z3.Or(new_anchor > highest, new_anchor < anchor2)),
            z3.And(pending < anchor2, z3.Or(new_anchor < lowest, new_anchor > anchor2)),
        )
    )
    res2 = s2.check()
    return ProofResult(
        "O1-O2",
        "TrailingAnchorOracle.sol",
        "100-yr Taylor compounding is overflow-free and re-anchoring stays strictly inside [lowest, highest]",
        "UNSAT" if res2 == z3.unsat else str(res2).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def run_all() -> list[ProofResult]:
    return [
        prove_v1a_fallback_exit_liquid_leg(),
        prove_v2a_last_withdrawer_safety(),
        prove_v2b_deposit_redeem_no_profit(),
        prove_v3_vault_adapter_cut_rounding(),
        prove_e1a_exit_book_fee_conservation(),
        prove_e1b_exit_book_3fill_share_burn_ceiling(),
        prove_e2_exit_book_no_dust_lock(),
        prove_b1_circuit_breaker_registry_bijection(),
        prove_b2_wsteth_rate_oracle_monotonicity(),
        prove_o1_o2_trailing_anchor_oracle_bounds(),
    ]


def main() -> int:
    t0 = time.perf_counter()
    results = run_all()
    passed = sum(1 for r in results if r.verdict == "UNSAT")
    print("=" * 88)
    print(f"CASE STUDY 03: Lido Lend (cfc464c) | {passed}/{len(results)} UNSAT ({time.perf_counter() - t0:.2f}s)")
    print("=" * 88)
    for r in results:
        print(f"[{r.theorem_id:5s}] {r.verdict:5s} ({r.elapsed_ms:6.2f} ms) | {r.module:24s} | {r.statement}")
    return 0 if passed == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
