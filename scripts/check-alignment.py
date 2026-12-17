#!/usr/bin/env python3
"""Check the eight Life definitions, six audited statements and Comparator targets."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
NAMESPACE = "Mathoverflow132687"

# FormalConjectures/Mathoverflow/132687.lean, e7cc25ef7907e85531f9d50f775cf9f341359c46.
# The two excerpts include documentation and end with a blank line. The four
# intervening finite-board lemmas live separately in LifeFinite.lean.
DEFINITIONS = (
    ("@[expose] public section", "/-- The finite calculation",
     "5ba57823a7521032bf2ba4b0a2cf0bd7d7f5aea0b1b02574eb710dc25302e3ec"),
    ("/-- Occurrence specifies", "/-- Does there exist",
     "3ad1e2e61ed4ee4eb84b3aa833e4ee2483772c3399f633884ae136858c9d4fb2"),
)

# The statement keeps the full Mathlib import. The proof imports just the
# required modules. Pin the whole statement as well as both definition blocks.
CHALLENGE_SHA256 = "f001ea614664713a11e03b1f3a489cab986eadb2b03aa192a68c39569fd8c51b"
PROOF_IMPORTS = """public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Tactic.IntervalCases
"""

# fc3/AuditFC3LifeBox.lean, 84a5ca8dd5843efb60c0e2288c9c1c778ff6c338.
# Each digest covers the original "theorem audit_..." through " :=\n".
AUDIT = {
    "no_superstable_in_box55": "e05b8d11bf4cf300e72b68106cd794d465be1821ca616be6311d5cdfab0a4147",
    "extinction_box55": "ce7d6468ddc5585a28fe2feb48c7a14500a8ec61e649cbe42d512d381fc1317a",
    "extinction_box44": "502a191d6b81ad0ae746b6b17367f9ab85cf888b2ee0f0c579c1ae2f8bb3a62a",
    "extinction_box45": "9423d789d550df2e82f432ff43535829da341d7dfd0184b63a502652ccce491d",
    "finite_attack_box55": "d1addd75c4490851b845b2f9428813392eb16e5c1ff5e8a76c99258b0e107b03",
    "no_superstable_separated": "c9bc4baa4c54b0f39b1b4286a75f99f3dcee12472ca02705ee7320d2baa762eb",
}


def excerpt(text, start, stop):
    try:
        left = text.index(start)
        return text[left:text.index(stop, left)]
    except ValueError:
        raise ValueError(f"Expected a block from {start!r} to {stop!r}") from None


def check_definitions(challenge, upstream):
    definitions = (ROOT / "LifeDefs.lean").read_text(encoding="utf-8")
    if sha256((ROOT / "Challenge.lean").read_bytes()).hexdigest() != CHALLENGE_SHA256:
        raise ValueError("Challenge.lean differs from 26091dc")
    prefix = definitions.replace(PROOF_IMPORTS, "public import Mathlib\n", 1)
    if definitions.count(PROOF_IMPORTS) != 1 or not challenge.startswith(prefix + "\n"):
        raise ValueError("Challenge and LifeDefs differ beyond the pinned imports")
    names = re.findall(r"^(?:abbrev|def) (\w+)", challenge, re.MULTILINE)
    if names != ["Cell", "Board", "offsets", "step", "boardOf", "finiteStep",
                 "Matches", "IsSuperstable"]:
        raise ValueError("Unexpected definitions in Challenge")
    # The local excerpts are adjacent, followed by the namespace terminator.
    local_stops = (DEFINITIONS[1][0], f"end {NAMESPACE}\n")
    for (start, stop, digest), local_stop in zip(DEFINITIONS, local_stops):
        block = excerpt(definitions, start, local_stop)
        if sha256(block.encode()).hexdigest() != digest:
            raise ValueError(f"Definition block beginning {start!r} differs from e7cc25ef")
        if upstream is not None and block != excerpt(upstream, start, stop):
            raise ValueError(f"Definition block beginning {start!r} differs from supplied source")
    return challenge[len(prefix):]


def headers(text, module):
    scope = excerpt(text, f"namespace {NAMESPACE}\n", f"end {NAMESPACE}\n")
    names = re.findall(r"^theorem (\w+)", scope, re.MULTILINE)
    if names != list(AUDIT):
        raise ValueError(f"{module} must declare the six advertised theorems in order")
    return {name: excerpt(scope, f"theorem {name} ", " := by\n") for name in names}


def check_statements(challenge, solution, audit):
    statements = headers(challenge, "Challenge")
    proofs = headers(solution, "Solution")
    for name, digest in AUDIT.items():
        if statements[name] != proofs[name]:
            raise ValueError(f"Challenge and Solution differ on {name}")
        original = statements[name].replace("theorem ", "theorem audit_", 1) + " :=\n"
        if sha256(original.encode()).hexdigest() != digest:
            raise ValueError(f"{name} differs from the original audit at 84a5ca8")
        if audit is not None:
            start = f"theorem audit_{name} "
            if original != excerpt(audit, start, " :=\n") + " :=\n":
                raise ValueError(f"{name} differs from the supplied audit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, nargs="?", help="original 132687.lean")
    parser.add_argument("--audit", type=Path, help="original AuditFC3LifeBox.lean")
    args = parser.parse_args()
    challenge = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    solution = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    upstream = args.upstream.read_text(encoding="utf-8") if args.upstream else None
    audit = args.audit.read_text(encoding="utf-8") if args.audit else None
    statements = check_definitions(challenge, upstream)
    check_statements(statements, solution, audit)

    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if config != {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": [f"{NAMESPACE}.{name}" for name in AUDIT],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }:
        raise ValueError("Unexpected Comparator fields, modules, theorems or permitted axioms")
    print("8 definitions match e7cc25ef. All 6 statements match 84a5ca8 and Comparator.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        raise SystemExit(f"Alignment check failed: {error}") from None
