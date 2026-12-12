# Case Study 02 — Alchemix v3 Yield Strategies & Core CDP Liquidation Math

- **Repository:** [`alchemix-finance/v3`](https://github.com/alchemix-finance/v3)
- **Audited Commit:** `3e8abe6` (`master`, deployed mainnet & Base strategies)
- **Verification Engine:** Z3 SMT (`QF_NIA` exact Euclidean division & fixed-point bounds)
- **Result:** **6 / 6 `UNSAT` (Proven Sound)**

## Verified Invariant Matrix

| ID | Contract / Module | Formal Property Proven (`UNSAT` of Negation) |
|---|---|---|
| `Z1a` | `FluidLiteETHStrategy.sol` | Under ceil-rounded vault withdraw fees, `_grossUpForWithdrawFee` guarantees `gross - getWithdrawFee(gross) >= net` for all `net >= 1, 1 <= feePct <= 50_000`. |
| `Z1b` | `FluidLiteETHStrategy.sol` | Under floor-rounded iETHv2 vault withdraw fees (`floor(gross * feePct / 1e6)`), `gross - fee >= net` holds unconditionally across all `0 <= feePct < 1e6`. |
| `Z2` | `FluidLiteETHStrategy.sol` | Price-band clamping (`_totalValue`) guarantees `lower <= anchorPps <= upper`, upper-spike clamping keeps `reported <= raw`, and in-band reporting is exact (`reported == raw`). |
| `Z3` | `SFraxETHStrategy.sol` & `EtherfiEETHStrategy.sol` | Ceiling-rounded `maxIn` covers deallocation `shortfall` at maximum allowed slippage, and pending-exit NAV capping (`min(livePayout, face)`) never over-marks vault NAV. |
| `Z4` | `MorphoBlueMarketStrategy.sol` | Virtual-share floor valuation satisfies `expectedSupplyAssets <= totalSupplyAssets`, and `previewAdjustedWithdraw` never exceeds withdrawable liquidity (`idle + min(position, availableLiquidity)`). |
| `Z5` | `AlchemistV3.sol` | Core partial liquidation (`calculateLiquidation`) always satisfies `debtToBurn <= debt` and `grossCollateralToSeize <= collateral` across all valid collateralization and fee bounds. |

## Run Locally

```bash
python case-studies/02-alchemix-v3-yield-strategies/verify_alchemix_v3_strategies.py
```
