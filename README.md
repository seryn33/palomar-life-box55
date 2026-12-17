# No superstable window fits in a 5 × 5 square in Conway's Game of Life

A finite window prescribes which cells are live and which are dead. Call it
**superstable** if it contains a live cell and the same pattern must reappear
at the same coordinates at some positive time, for every initial exterior.
The exterior may be infinite. The time may depend on the exterior.

We prove that **the smallest axis-aligned rectangle containing a superstable
window must have width or height at least six**. This is a verified
computational lower bound for
[Joel David Hamkins's Question 1 on MathOverflow](https://mathoverflow.net/questions/132687).
Whether any finite superstable window exists remains open.

## What the proof establishes

[Challenge.lean](Challenge.lean) gives the definitions and six statements in
`Mathoverflow132687`. [Solution.lean](Solution.lean) proves each one. The lattice
is the whole integer plane with the synchronous B3/S23 rule.

* `no_superstable_in_box55` excludes every subset of every translated 5 × 5
  square, including windows with holes. Superstability already requires the
  live set to be nonempty and contained in the window.
* The three extinction theorems below prescribe every cell inside a rectangle.
  There exists an initial extension using only the two-cell margin outside it,
  with all more distant cells dead. By the indicated generation the entire
  board is empty. The extension can depend on the filling.

| Theorem | Prescribed rectangle | Initial support fits in | Empty by generation |
| --- | --- | --- | --- |
| `extinction_box55` | 5 × 5 | 9 × 9 | 5 |
| `extinction_box44` | 4 × 4 | 8 × 8 | 3 |
| `extinction_box45` | 4 × 5 | 8 × 9 | 4 |

* `finite_attack_box55` gives a stronger failure of recurrence for a nonempty
  live set in any such 5 × 5 subwindow. A matching initial board supported
  within the concentric 17 × 17 square dies by generation five and never
  matches again at any positive time.
* `no_superstable_separated` covers a finite family of translated 5 × 5 squares.
  They must cover the prescribed live cells. Any two origins differ by at
  least 19 in at least one coordinate. The window must avoid the outer two-cell
  margin of each square. Prescribed dead cells may extend beyond these margins.
  Under these hypotheses the pattern cannot be superstable.

## Why extinction suffices

An extension that dies can still match the window a second time. If the
pattern were superstable, every return would force another return, since the
board at that time is itself a matching initial board. This would give
arbitrarily late matches, which is impossible once the board is empty.
For a subwindow, set all unspecified cells of the square dead before choosing
the margin. See [LifeExtinction](LifeExtinction.lean).

To obtain a board with no return at all, start the evolution at its last
match, at most four ticks after the initial filling. Live cells can spread
at most one lattice unit per coordinate per tick, so enlarging the 9 × 9
support by four on each side gives 17 × 17. For separated squares, the
backward cone of a cell at generation five can meet at most one initial
9 × 9 support. See [LifeAttack](LifeAttack.lean) and
[LifeSeparated](LifeSeparated.lean).

## Checking all 33,554,432 fillings

[LifeOrbits](LifeOrbits.lean) uses the eight symmetries of a square on eight
boundary sites, omitting corners and edge midpoints. The 256 assignments
to those sites reduce to 43 representatives. Each representative leaves
17 independent bits. The proof checks 43 × 131,072 = 5,636,096 fillings
directly and transports the result to all 2²⁵ fillings by symmetry.
The smaller rectangles have their own certificates.

[LifeData](LifeData.lean) splits each 5 × 5 representative into four panels
of 32,768 fillings. The smaller rectangles use 2 and 32 panels respectively.
Each of the 206 panels has its own proof by `decide +kernel`. The two children
of a block with index `b` have indices `2*b` and `2*b+1`. The proof of
`Checked.join` recovers the original filling index in either half.

[LifeSearch](LifeSearch.lean) is an **untrusted search oracle**. It first
tries a common family of one-cell margins. Fourteen bits per filling select
a trial. If those trials fail, a deterministic search can use both rings,
and the certificate records the extra live cells for that filling.
[LifeWitness](LifeWitness.lean) expresses the resulting margins with shifts
and bit operations on natural numbers, using literals of at most 4,096 bits.
[LifeCalc](LifeCalc.lean) reconstructs the prescribed interior independently.

One bit position in a word represents one filling. [LifePacked](LifePacked.lean)
proves that the circuit implements B3/S23. Each tick computes the parity
and carry of a row once and aligns them with shifts. The working grid has
13 × 13 cells, with two guard cells on each side of the central 9 × 9.
After every tick the checker recentres the result and rejects any live bit
outside that central square. [LifePanel](LifePanel.lean) proves that a live
cell has a predecessor close enough for this test to detect any escape.
Thus the same padding can be reused, and the final zero test establishes
extinction on the entire integer plane. [LifeFinite](LifeFinite.lean) relates
this evolution to `finiteStep`.

## Sources and scope

The eight definitions in the Challenge and [LifeDefs](LifeDefs.lean) come from
[formal-conjectures at e7cc25ef](https://github.com/google-deepmind/formal-conjectures/blob/e7cc25ef7907e85531f9d50f775cf9f341359c46/FormalConjectures/Mathoverflow/132687.lean).
The Challenge imports Mathlib. LifeDefs imports only the required Mathlib
modules. The port omits the upstream
classification attributes, examples and unrestricted existence statement.
The four lemmas on finite evolution and the empty board are included locally.

Samuel De Queiroz is the author and responsible maintainer. The basis for
this port is his local Lean 4.34.1 development, revision
`84a5ca8dd5843efb60c0e2288c9c1c778ff6c338`, and the accompanying report
`RAPPORT_LIFE_COMPRESS.txt`. The six theorem signatures use the explicit
rectangles of `fc3/AuditFC3LifeBox.lean`. The previous revision has no known
public permalink. This repository includes the complete proof of these results.
OpenAI Codex assisted with the port, performance changes, documentation and
local verification. Independent human review is not claimed. Novelty is unknown.
See [formalization.yaml](formalization.yaml) and [NOTICE](NOTICE) for credits.
The package is licensed under [Apache 2.0](LICENSE).

## Reproduction

Lean and Mathlib are pinned to **v4.35.0**. With the pinned dependencies
available, run the following from the repository root.

```sh
lake --wfail build
lake build Challenge
for file in *.lean; do lake env leanchecker -v "${file%.lean}" || exit 1; done
printf '%s\n' 'import Solution' '#print axioms Mathoverflow132687.no_superstable_in_box55' | lake env lean --stdin
python3 scripts/check-lean-sources.py
python3 scripts/check-alignment.py
scripts/validate-formalization.rb
```

The default target builds Solution and its entire proof dependency tree.
The separate Challenge produces six expected unfinished-proof warnings.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
[Comparator](comparator.json) checks all six statements and follows the
bodies of the definitions they use. There are no definition holes.
The alignment script checks the full Challenge digest and allows only the
listed change of imports in the shared prefix. It checks pinned digests
for the definitions and theorem statements. It can also compare the originals
directly with `python3 scripts/check-alignment.py 132687.lean --audit AuditFC3LifeBox.lean`.

Lake precompiles **only LifeSearch**. This requires a working C toolchain
and permission to load the resulting shared library during elaboration.
The library is built from source under `.lake`. In a clean build with
precompilation disabled, the interpreted search exceeded the existing
2,000,000 heartbeat budget on the first 5 × 5 panel tested. Kernel replay
uses only the resulting proof terms. No generated table or binary is tracked.

On Linux with bubblewrap and the dependency cache available, run
`scripts/verify-comparator.sh` for a sandboxed check with the toolchain's
Lean, con-ron and NanoDa. The script uses the default con-ron
worker count. Only the temporary configuration names
external executables. The [manual preflight](.github/workflows/palomar-preflight.yml)
calls the pinned Palomar workflow for a responsible author or maintainer.
Palomar uses its own protected exports and checker versions. A local run
does not establish a registry preflight result.
