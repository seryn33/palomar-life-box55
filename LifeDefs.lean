/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Samuel De Queiroz (Prompt ID)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# Superstability in Conway's Game of Life

Definitions from FormalConjectures/Mathoverflow/132687.lean at
`e7cc25ef7907e85531f9d50f775cf9f341359c46`, with Mathlib as the sole import.
A board may have infinitely many live cells. The exterior of the window
is arbitrary, and each matching board has its own positive return time.
-/

@[expose] public section

namespace Mathoverflow132687

/-- Coordinates of a cell on the square lattice. -/
abbrev Cell := ℤ × ℤ

/-- A board records the state of every cell, with `true` meaning alive. -/
abbrev Board := Cell → Bool

/-- The eight Moore-neighborhood offsets. -/
def offsets : Finset Cell :=
  {(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)}

/-- One synchronous B3/S23 update. At each cell only eight neighboring bits are read. -/
def step (b : Board) (p : Cell) : Bool :=
  let n := (offsets.filter fun d ↦ b (p - d)).card
  decide (n = 3 ∨ n = 2 ∧ b p = true)

/-- The board with precisely the members of `s` alive. -/
def boardOf (s : Finset Cell) : Board := fun p ↦ decide (p ∈ s)

/-- A finite step checks the union of the neighborhoods of the currently living cells. -/
def finiteStep (s : Finset Cell) : Finset Cell :=
  (s.biUnion fun q ↦ offsets.image (q + ·)).filter (fun p ↦ step (boardOf s) p)

/-- Occurrence specifies both live and dead cells on a finite window. -/
def Matches (window live : Finset Cell) (b : Board) : Prop :=
  window.filter (fun p ↦ b p) = live

/-- A superstable pattern has a live cell and returns on the same window at a positive time
for every initial board which matches it. The return time may depend on the whole board.
The cells in `window \\ live` are prescribed dead. Starting from an arbitrary occurrence
at time zero suffices because the update is autonomous. -/
def IsSuperstable (window live : Finset Cell) : Prop :=
  live.Nonempty ∧ live ⊆ window ∧ ∀ b : Board, Matches window live b →
    ∃ t : ℕ, 0 < t ∧ Matches window live (step^[t] b)

end Mathoverflow132687
