#!/usr/bin/env python3
"""Standalone Z3 SMT Formal Soundness Proofs for Alchemix v3 (@ 3e8abe6).

Proves 6 mathematical invariants (`6/6 UNSAT`) across deployed mainnet/Base
yield strategies and core CDP liquidation math:
  - Z1a / Z1b: FluidLiteETHStrategy._grossUpForWithdrawFee (ceil & floor fee models)
  - Z2:        FluidLiteETHStrategy._totalValue price-band & flash-spike clamping
  - Z3:        SFraxETHStrategy & EtherfiEETHStrategy slippage & pending-exit NAV cap
  - Z4:        MorphoBlueMarketStrategy virtual-share solvency & withdraw preview caps
  - Z5:        AlchemistV3.calculateLiquidation partial-liquidation debt/collateral bounds

Dependencies: z3-solver only (zero external imports).
"""

from __future__ import annotations

from dataclasses import dataclass
import sys
import time
from z3 import And, If, Int, Or, Solver, unsat

TIMEOUT_MS = 15_000
BPS = 10_000
FEE_SCALE = 1_000_000
WAD = 10**18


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


def prove_z1a_fluid_gross_up_ceil_fee() -> ProofResult:
    """FluidLiteETHStrategy._grossUpForWithdrawFee under worst-case ceil vault fee."""
    t0 = time.perf_counter()
    s = _solver()
    net, fee_pct, abs_min = Int("net"), Int("fee_pct"), Int("abs_min")
    s.add(net >= 1, net <= 10**22, fee_pct >= 1, fee_pct <= 50_000, abs_min >= 0, abs_min <= 10**16)

    g_pct, r_g = Int("g_pct"), Int("r_g")
    denom = FEE_SCALE - fee_pct
    s.add(g_pct * denom - net * FEE_SCALE == r_g, r_g >= 0, r_g < denom)
    gross = If(net + abs_min > g_pct, net + abs_min, g_pct)

    p_fee, r_p = Int("p_fee"), Int("r_p")
    s.add(p_fee * FEE_SCALE - gross * fee_pct == r_p, r_p >= 0, r_p < FEE_SCALE)
    actual_fee = If(abs_min > p_fee, abs_min, p_fee)

    s.add(gross - actual_fee < net)
    res = s.check()
    return ProofResult(
        "Z1a",
        "FluidLiteETHStrategy.sol",
        "Gross-up guarantees gross - ceil_fee(gross) >= net for all net >= 1",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_z1b_fluid_gross_up_floor_fee() -> ProofResult:
    """FluidLiteETHStrategy._grossUpForWithdrawFee under floor-rounded iETHv2 fee."""
    t0 = time.perf_counter()
    s = _solver()
    net, fee_pct, abs_min = Int("net"), Int("fee_pct"), Int("abs_min")
    s.add(net >= 1, net <= 10**22, fee_pct >= 0, fee_pct < FEE_SCALE, abs_min >= 0, abs_min <= 10**18)

    g_pct, r_g = Int("g_pct"), Int("r_g")
    denom = FEE_SCALE - fee_pct
    s.add(g_pct * denom - net * FEE_SCALE == r_g, r_g >= 0, r_g < denom)
    gross = If(net + abs_min > g_pct, net + abs_min, g_pct)

    p_fee, r_p = Int("p_fee"), Int("r_p")
    s.add(gross * fee_pct == p_fee * FEE_SCALE + r_p, r_p >= 0, r_p < FEE_SCALE)
    actual_fee = If(abs_min > p_fee, abs_min, p_fee)

    s.add(gross - actual_fee < net)
    res = s.check()
    return ProofResult(
        "Z1b",
        "FluidLiteETHStrategy.sol",
        "Gross-up guarantees gross - floor_fee(gross) >= net across full fee domain",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_z2_fluid_price_band_clamping() -> ProofResult:
    """FluidLiteETHStrategy._totalValue band ordering, in-band exactness, and upper-spike clamping."""
    t0 = time.perf_counter()
    s = _solver()
    anchor, live, raw = Int("anchor"), Int("live"), Int("raw")
    base_bps, up_day, down_day, max_up, max_down, elapsed = (
        Int("base_bps"),
        Int("up_day"),
        Int("down_day"),
        Int("max_up"),
        Int("max_down"),
        Int("elapsed"),
    )
    s.add(anchor >= 10**15, anchor <= 10**21, live >= 1, live <= 10**22, raw >= 1, raw <= 10**24)
    s.add(base_bps >= 0, base_bps < BPS, up_day >= 0, up_day < BPS, down_day >= 0, down_day < BPS)
    s.add(max_up >= base_bps, max_up < BPS, max_down >= base_bps, max_down < BPS)
    s.add(elapsed >= 0, elapsed <= 365 * 86400)

    u_acc, r_ua = Int("u_acc"), Int("r_ua")
    d_acc, r_da = Int("d_acc"), Int("r_da")
    s.add(up_day * elapsed == u_acc * 86400 + r_ua, r_ua >= 0, r_ua < 86400)
    s.add(down_day * elapsed == d_acc * 86400 + r_da, r_da >= 0, r_da < 86400)
    up_room = If(base_bps + u_acc > max_up, max_up, base_bps + u_acc)
    down_room = If(base_bps + d_acc > max_down, max_down, base_bps + d_acc)

    upper, r_up = Int("upper"), Int("r_up")
    lower, r_lo = Int("lower"), Int("r_lo")
    s.add(anchor * (BPS + up_room) == upper * BPS + r_up, r_up >= 0, r_up < BPS)
    s.add(anchor * (BPS - down_room) == lower * BPS + r_lo, r_lo >= 0, r_lo < BPS)

    clamped = If(live > upper, upper, If(live < lower, lower, live))
    reported, r_rep = Int("reported"), Int("r_rep")
    s.add(raw * clamped == reported * live + r_rep, r_rep >= 0, r_rep < live)

    s.add(
        Or(
            lower > anchor,
            upper < anchor,
            And(live > upper, reported > raw),
            And(live >= lower, live <= upper, reported != raw),
        )
    )
    res = s.check()
    return ProofResult(
        "Z2",
        "FluidLiteETHStrategy.sol",
        "Band satisfies lower <= anchor <= upper, spike clamping keeps reported <= raw, and in-band is exact",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_z3_async_lst_exit_and_slippage() -> ProofResult:
    """SFraxETHStrategy slippage ceiling & EtherfiEETHStrategy pending-exit NAV cap."""
    t0 = time.perf_counter()
    s = _solver()
    shortfall, slip = Int("shortfall"), Int("slip")
    s.add(shortfall >= 1, shortfall <= 10**24, slip >= 0, slip < 5_000)

    max_in, r_m = Int("max_in"), Int("r_m")
    denom = BPS - slip
    s.add(max_in * denom - shortfall * BPS == r_m, r_m >= 0, r_m < denom)

    min_out, r_o = Int("min_out"), Int("r_o")
    s.add(max_in * denom == min_out * BPS + r_o, r_o >= 0, r_o < BPS)

    face, live_payout, marked = Int("face"), Int("live_payout"), Int("marked")
    s.add(face >= 0, live_payout >= 0)
    s.add(marked == If(live_payout > face, face, live_payout))

    s.push()
    s.add(Or(min_out < shortfall, marked > face, marked > live_payout))
    res = s.check()
    return ProofResult(
        "Z3",
        "SFraxETH/EtherfiStrategy",
        "Ceiling maxIn covers shortfall at max slippage and pending-exit NAV never exceeds face or live value",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_z4_morpho_blue_strategy_solvency() -> ProofResult:
    """MorphoBlueMarketStrategy virtual-share floor valuation & liquidity-capped preview."""
    t0 = time.perf_counter()
    s = _solver()
    shares, tot_shares, tot_assets = Int("shares"), Int("tot_shares"), Int("tot_assets")
    idle, avail_liq, amount, slip = Int("idle"), Int("avail_liq"), Int("amount"), Int("slip")
    s.add(shares >= 0, tot_shares >= shares, tot_assets >= 0, tot_assets <= 10**24, tot_shares <= 10**30)
    s.add(idle >= 0, avail_liq >= 0, amount >= 1, slip >= 0, slip < 5_000)

    pos, r_p = Int("pos"), Int("r_p")
    s.add(shares * (tot_assets + 1) == pos * (tot_shares + 10**6) + r_p, r_p >= 0, r_p < tot_shares + 10**6)

    min_pos_liq = If(pos < avail_liq, pos, avail_liq)
    withdrawable = idle + min_pos_liq
    capped = If(amount < withdrawable, amount, withdrawable)
    preview, r_pr = Int("preview"), Int("r_pr")
    s.add(capped * (BPS - slip) == preview * BPS + r_pr, r_pr >= 0, r_pr < BPS)

    s.add(Or(pos > tot_assets, preview > amount, preview > withdrawable))
    res = s.check()
    return ProofResult(
        "Z4",
        "MorphoBlueMarketStrategy",
        "expectedSupplyAssets <= totalSupplyAssets and previewAdjustedWithdraw <= withdrawable liquidity",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def prove_z5_alchemist_liquidation_bounds() -> ProofResult:
    """AlchemistV3.calculateLiquidation partial-liquidation debt and collateral bounds."""
    t0 = time.perf_counter()
    s = _solver()
    collat, debt, target_m, fee_bps = Int("collat"), Int("debt"), Int("target_m"), Int("fee_bps")
    s.add(debt >= 1, debt <= 10**24, collat > debt, collat <= 10**25)
    s.add(target_m >= WAD + 10**16, target_m <= 3 * WAD, fee_bps >= 0, fee_bps < BPS)

    surplus = collat - debt
    fee, r_fee = Int("fee"), Int("r_fee")
    s.add(surplus * fee_bps == fee * BPS + r_fee, r_fee >= 0, r_fee < BPS)
    adj_collat = collat - fee

    md, r_md = Int("md"), Int("r_md")
    s.add(target_m * debt == md * WAD + r_md, r_md >= 0, r_md < WAD)
    s.add(md > adj_collat)
    num = md - adj_collat
    denom = target_m - WAD

    debt_to_burn, r_db = Int("debt_to_burn"), Int("r_db")
    s.add(num * WAD == debt_to_burn * denom + r_db, r_db >= 0, r_db < denom)
    gross = debt_to_burn + fee

    s.add(Or(debt_to_burn > debt, gross > collat))
    res = s.check()
    return ProofResult(
        "Z5",
        "AlchemistV3.sol",
        "Partial liquidation strictly satisfies debtToBurn <= debt and grossCollateralToSeize <= collateral",
        "UNSAT" if res == unsat else str(res).upper(),
        round((time.perf_counter() - t0) * 1000, 2),
    )


def run_all() -> list[ProofResult]:
    return [
        prove_z1a_fluid_gross_up_ceil_fee(),
        prove_z1b_fluid_gross_up_floor_fee(),
        prove_z2_fluid_price_band_clamping(),
        prove_z3_async_lst_exit_and_slippage(),
        prove_z4_morpho_blue_strategy_solvency(),
        prove_z5_alchemist_liquidation_bounds(),
    ]


def main() -> int:
    t0 = time.perf_counter()
    results = run_all()
    passed = sum(1 for r in results if r.verdict == "UNSAT")
    print("=" * 88)
    print(f"CASE STUDY 02: Alchemix v3 (3e8abe6) | {passed}/{len(results)} UNSAT ({time.perf_counter() - t0:.2f}s)")
    print("=" * 88)
    for r in results:
        print(f"[{r.theorem_id:4s}] {r.verdict:5s} ({r.elapsed_ms:6.2f} ms) | {r.module:24s} | {r.statement}")
    return 0 if passed == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
