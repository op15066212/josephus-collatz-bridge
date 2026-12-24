#!/usr/bin/env python3
"""Discover uniform affine-descent residue classes for the least-uncovered search.

This is a bounded discovery tool, not a proof of Collatz convergence.  Lean
certificates in JosephusCircleRecovery.lean prove the listed affine branches
and lift them to every integer in each base residue class.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_LEAN = ROOT / "JosephusCircleRecovery.lean"
DEFAULT_BASE_LIST = "leastUncoveredBadResidues1048576"
ALLOWED_MOD96 = {7, 15, 27, 31, 39, 63, 79, 91}
FILTERS = (
    (768, "leastUncoveredBadResidues768"),
    (3072, "leastUncoveredBadResidues3072"),
    (12288, "leastUncoveredBadResidues12288"),
    (24576, "leastUncoveredBadResidues24576"),
    (32768, "leastUncoveredBadResidues32768"),
    (65536, "leastUncoveredBadResidues65536"),
    (262144, "leastUncoveredBadResidues262144"),
)


def read_nat_list(source: str, name: str) -> list[int]:
    match = re.search(
        rf"def {re.escape(name)}\s*:\s*List ℕ\s*:=\s*\[([\s\S]*?)\]",
        source,
    )
    if not match:
        raise ValueError(f"Lean list not found: {name}")
    tokens = [token.strip() for token in match.group(1).replace("\n", "").split(",")]
    if not tokens or any(not token.isdecimal() for token in tokens if token):
        raise ValueError(f"non-natural entry in Lean list: {name}")
    values = [int(token) for token in tokens if token]
    if len(values) != len(set(values)):
        raise ValueError(f"duplicate residue in Lean list: {name}")
    return values


def affine_descent(modulus: int, residue: int, fuel: int) -> tuple[int, int, int] | None:
    """Run the exact affine branch checker; return step, slope and intercept."""
    slope, intercept = modulus, residue
    for step in range(fuel + 1):
        if slope <= modulus and intercept < residue:
            return step, slope, intercept
        if step == fuel or slope % 2:
            return None
        if intercept % 2 == 0:
            slope //= 2
            intercept //= 2
        else:
            slope *= 3
            intercept = 3 * intercept + 1
    return None


def selftest() -> int:
    cases = (
        (96, 43, 8, (8, 81, 37)),
        (96, 55, 8, (8, 81, 47)),
        (96, 75, 8, (8, 81, 64)),
        (96, 87, 8, (8, 81, 74)),
    )
    for modulus, residue, fuel, expected in cases:
        actual = affine_descent(modulus, residue, fuel)
        if actual != expected:
            print(f"FAIL {modulus=} {residue=} expected={expected} got={actual}")
            return 1
    print(f"selftest: PASS ({len(cases)} exact affine branches)")
    return 0


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modulus", type=int, default=3_145_728)
    parser.add_argument("--budget", type=int, default=33)
    parser.add_argument("--project-mod", type=int, default=1_048_576)
    parser.add_argument("--lean-file", type=Path, default=DEFAULT_LEAN)
    parser.add_argument("--base-list", default=DEFAULT_BASE_LIST)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--json", action="store_true", help="emit the full projected base list as JSON")
    args = parser.parse_args(argv)

    if args.selftest:
        return selftest()
    if min(args.modulus, args.project_mod) <= 0 or args.budget < 0:
        parser.error("moduli must be positive and budget nonnegative")
    if args.modulus % args.project_mod:
        parser.error("--project-mod must divide --modulus")

    source = args.lean_file.read_text(encoding="utf8")
    exclusions = {
        modulus: set(read_nat_list(source, name))
        for modulus, name in FILTERS
    }
    expected = set(read_nat_list(source, args.base_list))
    candidates = (
        residue
        for residue in range(args.modulus)
        if residue % 96 in ALLOWED_MOD96
        and all(residue % modulus not in values for modulus, values in exclusions.items())
    )

    candidate_count = 0
    descent_count = 0
    projected: set[int] = set()
    steps: set[int] = set()
    slopes: set[int] = set()
    for residue in candidates:
        candidate_count += 1
        witness = affine_descent(args.modulus, residue, args.budget)
        if witness is None:
            continue
        descent_count += 1
        steps.add(witness[0])
        slopes.add(witness[1])
        projected.add(residue % args.project_mod)

    matches = projected == expected
    base_witnesses = [affine_descent(args.project_mod, residue, args.budget) for residue in sorted(projected)]
    base_certified = all(witness is not None for witness in base_witnesses)
    summary = {
        "modulus": args.modulus,
        "budget": args.budget,
        "project_mod": args.project_mod,
        "candidate_fine_classes": candidate_count,
        "uniform_descent_fine_classes": descent_count,
        "projected_base_classes": len(projected),
        "step_values": sorted(steps),
        "slope_values": sorted(slopes),
        "base_certified_all": base_certified,
        "base_step_values": sorted({witness[0] for witness in base_witnesses if witness is not None}),
        "base_slope_values": sorted({witness[1] for witness in base_witnesses if witness is not None}),
        "lean_list": args.base_list,
        "matches_lean_list": matches,
    }
    if args.json:
        print(json.dumps({**summary, "base_residues": sorted(projected)}, separators=(",", ":")))
    else:
        print(json.dumps(summary, ensure_ascii=False, indent=2))
    return 0 if matches and base_certified else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
