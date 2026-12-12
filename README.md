# EVM Formal Verification Portfolio (Z3 SMT + Differential Invariant Proofs)

[![Verified by Z3](https://github.com/unsat-labs/evm-formal-verification-portfolio/actions/workflows/verify.yml/badge.svg)](https://github.com/unsat-labs/evm-formal-verification-portfolio/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Standalone, reproducible **SMT formal verification proofs (`UNSAT`)** over production Ethereum smart-contract mathematics, state machines, and storage layouts — written directly in Python + `z3-solver` (`QF_NIA` / `QF_BV`) so every theorem can be re-verified locally or in GitHub Actions in seconds.

> **Disclosure & Ethics Policy:** This repository publishes **only** defensive `UNSAT` mathematical soundness proofs on public, open-source Ethereum protocol commits. Zero unpatched vulnerabilities, zero exploit payloads, and zero embargoed contest material appear anywhere in this repository.

---

## Methodology

Instead of relying solely on fuzzing samples or manual code review, each case study encodes the exact Solidity arithmetic and state-transition semantics into Z3:

1. **Exact Integer & Fixed-Point Semantics (`QF_NIA`):** Solidity `0.8+` Euclidean floor/ceiling division (`a == q * b + r, 0 <= r < b`), `WAD` (`1e18`) / `BPS` (`1e4`) / `1e6` fee scaling, virtual-share ERC-4626 rounding, and checked `uint40` / `uint104` / `uint128` / `uint256` overflow boundaries.
2. **Bit-Exact Layout & Index Proofs (`QF_BV` / Keccak-256):** Exact ERC-7201 storage-slot derivation (`keccak256(abi.encode(uint256(keccak256(id)) - 1)) & ~0xff`) and `uint32` bitmap index bijections.
3. **Inductive State-Machine Invariants:** Proving that swap-and-pop registry transitions, multi-step rounding ceilings, and trailing-anchor oracle drift preserve structural bijections and bounds across all reachable states.
4. **Companion ZK R1CS Formal Prover:** For zero-knowledge circuits (`.r1cs` / `.sym` / `.circom` over BN254 and Goldilocks), see our MIT-licensed companion tool **[`unsat-labs/unsat-zk`](https://github.com/unsat-labs/unsat-zk)** (capable of formally proving full 24-round `Keccak-256` with `239,176` R1CS constraints `PROVEN_STRONG_UNIQUE` in ~37s).

---

## Verified Open-Source Protocol Case Studies

All **28 theorems** across the 3 case studies below solve to **`100% UNSAT`** (zero counterexamples across the modeled input domain) in `< 5` seconds total on standard CPU hardware.

| # | Protocol | Audited Commit | Modules Verified | Proven `UNSAT` Theorems | Runnable Proof Suite |
|---|---|---|---|---:|---|
| 01 | **1inch SwapVM (`v1.2.0-rc.1`)** | [`1inch/swap-vm@6cbbfccd`](https://github.com/1inch/swap-vm/tree/6cbbfccd2f6402af7be4b4b35b8ce8ac53daab33) | `FeeProtocol`, `ProtocolFee`, `NativeOrderEscrow`, `VM`, `Extruction`, `StorageSlots`, `Invalidators`, `Decay` | **12 / 12** | [`verify_swapvm_invariants.py`](case-studies/01-1inch-swapvm-v1.2-math/verify_swapvm_invariants.py) |
| 02 | **Alchemix v3 Yield Strategies & Core CDP** | [`alchemix-finance/v3@3e8abe6`](https://github.com/alchemix-finance/v3/tree/3e8abe6) | `FluidLiteETHStrategy`, `SFraxETHStrategy`, `EtherfiEETHStrategy`, `MorphoBlueMarketStrategy`, `AlchemistV3` | **6 / 6** | [`verify_alchemix_v3_strategies.py`](case-studies/02-alchemix-v3-yield-strategies/verify_alchemix_v3_strategies.py) |
| 03 | **Lido Lend Markets** | [`lidofinance/lend-markets@cfc464c`](https://github.com/lidofinance/lend-markets/tree/cfc464c) | `LidoLendERC4626`, `LidoLendVaultAdapter`, `ExitBookLib`, `CircuitBreaker/Registry`, `WstEthRateOracle`, `TrailingAnchorOracleBase` | **10 / 10** | [`verify_lido_lend_invariants.py`](case-studies/03-lido-lend-market-invariants/verify_lido_lend_invariants.py) |

---

## Quick Start (Reproduce All 28 Z3 Proofs Locally)

```bash
git clone https://github.com/unsat-labs/evm-formal-verification-portfolio.git
cd evm-formal-verification-portfolio
python3 -m venv .venv
source .venv/bin/activate
pip install z3-solver pytest

# Run each standalone Z3 suite directly
python case-studies/01-1inch-swapvm-v1.2-math/verify_swapvm_invariants.py
python case-studies/02-alchemix-v3-yield-strategies/verify_alchemix_v3_strategies.py
python case-studies/03-lido-lend-market-invariants/verify_lido_lend_invariants.py

# Or run the full verification + repository hygiene test suite
pytest -q
```

---

## Pre-Launch & Differential PR Formal Verification Inquiries

Available for focused, engineering-first formal verification engagements covering:

- **Pre-Launch Mathematical Audits:** Z3 SMT (`QF_NIA` / `QF_BV`) proofs + Foundry invariant suites for DeFi vaults (ERC-4626), AMM/intent routers, lending markets, liquidation engines, and custom price oracles.
- **Differential PR Reviews:** Rapid invariant regression checks on high-risk production diffs (new yield strategies, fee math changes, storage layout upgrades) prior to mainnet deployment.
- **ZK Circuit Soundness Reviews:** Formal witness-uniqueness, BN254/Goldilocks field-aliasing, and post-`--O1` comparator domain verification for Circom / R1CS circuits via [`unsat-labs/unsat-zk`](https://github.com/unsat-labs/unsat-zk).

Email **[unsat.labs@proton.me](mailto:unsat.labs@proton.me)** or open a [GitHub issue](https://github.com/unsat-labs/evm-formal-verification-portfolio/issues) with the target repository, commit hash, and timeline.
