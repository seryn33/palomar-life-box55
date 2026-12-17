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

public import Mathlib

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

/-!
# A verified lower bound for MathOverflow 132687, Question 1

The unrestricted existence question remains open. Below, the finite sets
are windows and live cells on the full lattice, with no periodic boundary.
-/

public section

namespace Mathoverflow132687

/-- No window contained in a translate of the 5 × 5 square is superstable. -/
theorem no_superstable_in_box55 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ ((Finset.Icc (0 : ℤ) 4) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v)) :
    ¬ IsSuperstable W L := by
  sorry

/-- Every 5 × 5 filling extends within a two-cell margin to die by generation five. -/
theorem extinction_box55 (v : Cell) (L : Finset Cell)
    (hL : L ⊆ ((Finset.Icc (0 : ℤ) 4) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v)) :
    ∃ S : Finset Cell,
      S ⊆ ((Finset.Icc (0 : ℤ) 8) ×ˢ (Finset.Icc (0 : ℤ) 8)).image (· + (v - (2,2))) ∧
      ((Finset.Icc (0 : ℤ) 4) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v) ∩ S = L ∧
      finiteStep^[5] S = ∅ := by
  sorry

/-- For 4 × 4 the same margin suffices for extinction by generation three. -/
theorem extinction_box44 (v : Cell) (L : Finset Cell)
    (hL : L ⊆ ((Finset.Icc (0 : ℤ) 3) ×ˢ (Finset.Icc (0 : ℤ) 3)).image (· + v)) :
    ∃ S : Finset Cell,
      S ⊆ ((Finset.Icc (0 : ℤ) 7) ×ˢ (Finset.Icc (0 : ℤ) 7)).image (· + (v - (2,2))) ∧
      ((Finset.Icc (0 : ℤ) 3) ×ˢ (Finset.Icc (0 : ℤ) 3)).image (· + v) ∩ S = L ∧
      finiteStep^[3] S = ∅ := by
  sorry

/-- For 4 × 5 the same margin suffices for extinction by generation four. -/
theorem extinction_box45 (v : Cell) (L : Finset Cell)
    (hL : L ⊆ ((Finset.Icc (0 : ℤ) 3) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v)) :
    ∃ S : Finset Cell,
      S ⊆ ((Finset.Icc (0 : ℤ) 7) ×ˢ (Finset.Icc (0 : ℤ) 8)).image (· + (v - (2,2))) ∧
      ((Finset.Icc (0 : ℤ) 3) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v) ∩ S = L ∧
      finiteStep^[4] S = ∅ := by
  sorry

/-- For a nonempty live set, a matching 17 × 17 extension can avoid every positive return. -/
theorem finite_attack_box55 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ ((Finset.Icc (0 : ℤ) 4) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v))
    (hL : L ⊆ W) (hne : L.Nonempty) :
    ∃ S : Finset Cell,
      S ⊆ ((Finset.Icc (0 : ℤ) 16) ×ˢ (Finset.Icc (0 : ℤ) 16)).image (· + (v - (6,6))) ∧
      W ∩ S = L ∧ finiteStep^[5] S = ∅ ∧
      ∀ u : ℕ, 0 < u → W ∩ finiteStep^[u] S ≠ L := by
  sorry

/-- The live cells can also lie in finitely many 5 × 5 squares if their origins
are at least 19 apart in the maximum norm and their two-cell margins avoid the window. -/
theorem no_superstable_separated (V W L : Finset Cell)
    (live : ∀ p ∈ L, ∃ v ∈ V,
      p ∈ ((Finset.Icc (0 : ℤ) 4) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v))
    (free : ∀ v ∈ V, ∀ p ∈ W,
      p ∈ ((Finset.Icc (0 : ℤ) 8) ×ˢ (Finset.Icc (0 : ℤ) 8)).image (· + (v - (2,2))) →
      p ∈ ((Finset.Icc (0 : ℤ) 4) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v))
    (sep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → 19 ≤ |v.1 - w.1| ∨ 19 ≤ |v.2 - w.2|) :
    ¬ IsSuperstable W L := by
  sorry

end Mathoverflow132687
