# Case Study 03 — Lido Lend Markets (`LidoLendERC4626`, `ExitBook`, `CircuitBreaker`, `TrailingAnchorOracle`)

- **Repository:** [`lidofinance/lend-markets`](https://github.com/lidofinance/lend-markets)
- **Audited Commit:** `cfc464c`
- **Verification Engine:** Z3 SMT (`QF_NIA` exact ERC-4626 virtual-offset math, inductive array-bijection proof, 3rd-order Taylor compounding bounds)
- **Result:** **10 / 10 `UNSAT` (Proven Sound)**

## Verified Invariant Matrix

| ID | Contract / Module | Formal Property Proven (`UNSAT` of Negation) |
|---|---|---|
| `V1a` | `LidoLendERC4626.sol` | `fallbackExit` liquid-leg safety across both 18-dec WETH (`offset=0`) and 6-dec USDC (`offset=12`): `previewRedeem(shares) > liquidAssets ==> previewWithdraw(liquidAssets) <= shares`. |
| `V2a` | `LidoLendERC4626.sol` | Last-withdrawer safety across 18-dec & 6-dec vaults: redeeming `totalSupply` never underflows `_managedSupplyShares`. |
| `V2b` | `LidoLendERC4626.sol` | ERC-4626 deposit-then-redeem roundtrip is non-profitable (`redeem_out <= deposit`) across 18-dec & 6-dec virtual offsets. |
| `V3` | `LidoLendVaultAdapter.sol` | Per-cut settlement gap `debtCanceled - seizedOracleValue` is strictly bounded (`<= 3 wei`) across realistic WETH/wstETH borrow indices. |
| `E1a` | `ExitBookLib.sol` | Per-fill fee split strictly conserves `receiverAssets + fillerReward + serviceCut == fillAssets` with monotonic ramp rate and zero overflow/underflow. |
| `E1b` | `ExitBookBase.sol` | Cumulative ceiling-rounded share burn across `K=3` partial fills never exceeds the specified bound `M + K - 1`. |
| `E2` | `ExitBookBase.sol` | No valid partial fill can ever leave a positive remainder unfillable by the final fill (zero dust-lock states). |
| `B1` | `CircuitBreaker/Registry.sol` | Inductive proof of `setPauser(pausable, newPauser)` (`N=4, M=3`): preserves exact 1-based array bijection and `pausableCount[p]` across insert, replace, self-update, and swap-and-pop removal. |
| `B2` | `WstEthRateOracle.sol` | `1e36` oracle scaling is monotonically non-decreasing in pooled ETH and `uint256` overflow-free up to `1e27` wei supply. |
| `O1–O2` | `TrailingAnchorOracleBase.sol` | 100-year `wTaylorCompounded` rise/fall calculations cannot overflow `uint256` or underflow `anchor`, upward drift preserves `uint104` monotonicity, and re-anchoring stays strictly within `[lowest, highest]` and non-zero. |

## Run Locally

```bash
python case-studies/03-lido-lend-market-invariants/verify_lido_lend_invariants.py
```
