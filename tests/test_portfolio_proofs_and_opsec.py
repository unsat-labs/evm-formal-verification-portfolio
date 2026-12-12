"""End-to-end Z3 proof verification & strict OpSec hygiene test suite.

Verifies:
1. All 3 standalone case-study Z3 verification scripts exit 0 and prove 100% UNSAT.
2. Zero AppleDouble `._*` sidecar files exist anywhere in the repository.
3. Zero forbidden private infrastructure, host path, contest embargo, or credential strings
   exist in ANY tracked/untracked repository file OR in git commit metadata (`git log`).
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parents[1]

_EXCLUDED_DIRS = frozenset({".git", ".venv", "venv", "__pycache__", ".pytest_cache"})

# Assembled from fragments so this test file itself never contains literal forbidden strings.
_FORBIDDEN_CI: tuple[str, ...] = (
    ".".join(("213", "199", "")),
    "".join(("con", "tabo")),
    "".join(("vmd", "195275")),
    "".join(("trai", "der")),
    "_".join(("whale", "watcher")),
    "_".join(("contest", "watcher")),
    "".join(("tele", "gram")),
    "".join(("moj", "taba")),
    "/" + "users" + "/",
    "/" + "volumes" + "/",
    "".join(("crucial", "_x10")),
    "/" + "home" + "/" + "deploy",
    "".join(("poly", "ester")),
    "".join(("auto", "handler")),
    "_".join(("protocol", "pitfalls")),
    "_".join(("guard", "consistency")),
    "_".join(("formal", "security", "platform")),
)

_FORBIDDEN_CS: tuple[str, ...] = (
    "".join(("TOK", "EN")),
)

_PROOF_SCRIPTS: tuple[tuple[str, str], ...] = (
    ("case-studies/01-1inch-swapvm-v1.2-math/verify_swapvm_invariants.py", "12/12 UNSAT"),
    ("case-studies/02-alchemix-v3-yield-strategies/verify_alchemix_v3_strategies.py", "6/6 UNSAT"),
    ("case-studies/03-lido-lend-market-invariants/verify_lido_lend_invariants.py", "10/10 UNSAT"),
)


def _iter_repo_files(root: Path):
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        rel_parts = p.relative_to(root).parts
        if any(part in _EXCLUDED_DIRS or part.endswith(".egg-info") for part in rel_parts):
            continue
        yield p


def test_all_three_case_study_z3_proofs_are_100_percent_unsat() -> None:
    for rel_script, expected_marker in _PROOF_SCRIPTS:
        script_path = REPO_ROOT / rel_script
        assert script_path.is_file(), f"Missing proof script: {rel_script}"
        proc = subprocess.run(
            [sys.executable, str(script_path)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        assert proc.returncode == 0, f"{rel_script} failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        assert expected_marker in proc.stdout, f"Expected {expected_marker!r} in output of {rel_script}:\n{proc.stdout}"


def test_no_appledouble_sidecar_files() -> None:
    sidecars = [
        p.relative_to(REPO_ROOT).as_posix()
        for p in _iter_repo_files(REPO_ROOT)
        if p.name.startswith("._")
    ]
    assert sidecars == [], f"AppleDouble sidecars found: {sidecars}"


def test_zero_opsec_leaks_in_files_and_git_history() -> None:
    leaks: list[str] = []

    for fp in _iter_repo_files(REPO_ROOT):
        rel = fp.relative_to(REPO_ROOT).as_posix()
        text = fp.read_bytes().decode("utf-8", errors="ignore")
        text_low = text.lower()
        for pat in _FORBIDDEN_CI:
            if pat in text_low:
                leaks.append(f"{rel} matched forbidden pattern ({len(pat)} chars)")
        for pat_cs in _FORBIDDEN_CS:
            if pat_cs in text:
                leaks.append(f"{rel} matched case-sensitive forbidden pattern ({len(pat_cs)} chars)")

    git_dir = REPO_ROOT / ".git"
    if git_dir.is_dir():
        log_proc = subprocess.run(
            ["git", "log", "--all", "--format=%an <%ae> | %cn <%ce> | %s | %b"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        if log_proc.returncode == 0 and log_proc.stdout.strip():
            log_text = log_proc.stdout
            log_low = log_text.lower()
            for pat in _FORBIDDEN_CI:
                if pat in log_low:
                    leaks.append(f"git log matched forbidden pattern ({len(pat)} chars)")
            for pat_cs in _FORBIDDEN_CS:
                if pat_cs in log_text:
                    leaks.append(f"git log matched case-sensitive forbidden pattern ({len(pat_cs)} chars)")

    assert leaks == [], f"OpSec hygiene violations detected: {leaks}"
