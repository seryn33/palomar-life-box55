/-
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

public import LifeAttack
public import LifeSeparated

/-!
# Exclusion and finite extensions on the full lattice

The statements use the explicit rectangles of the original small-window audit.
-/

public section

namespace Mathoverflow132687

/-- No window contained in a translate of the 5 × 5 square is superstable. -/
theorem no_superstable_in_box55 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ ((Finset.Icc (0 : ℤ) 4) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v)) :
    ¬ IsSuperstable W L := by
  exact FC3LifeBox.no_superstable_in_box55 v W L hW

/-- Every 5 × 5 filling extends within a two-cell margin to die by generation five. -/
theorem extinction_box55 (v : Cell) (L : Finset Cell)
    (hL : L ⊆ ((Finset.Icc (0 : ℤ) 4) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v)) :
    ∃ S : Finset Cell,
      S ⊆ ((Finset.Icc (0 : ℤ) 8) ×ˢ (Finset.Icc (0 : ℤ) 8)).image (· + (v - (2,2))) ∧
      ((Finset.Icc (0 : ℤ) 4) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v) ∩ S = L ∧
      finiteStep^[5] S = ∅ := by
  exact FC3LifeBox.extinction_box55 v L hL

/-- For 4 × 4 the same margin suffices for extinction by generation three. -/
theorem extinction_box44 (v : Cell) (L : Finset Cell)
    (hL : L ⊆ ((Finset.Icc (0 : ℤ) 3) ×ˢ (Finset.Icc (0 : ℤ) 3)).image (· + v)) :
    ∃ S : Finset Cell,
      S ⊆ ((Finset.Icc (0 : ℤ) 7) ×ˢ (Finset.Icc (0 : ℤ) 7)).image (· + (v - (2,2))) ∧
      ((Finset.Icc (0 : ℤ) 3) ×ˢ (Finset.Icc (0 : ℤ) 3)).image (· + v) ∩ S = L ∧
      finiteStep^[3] S = ∅ := by
  exact FC3LifeBox.extinction_box44 v L hL

/-- For 4 × 5 the same margin suffices for extinction by generation four. -/
theorem extinction_box45 (v : Cell) (L : Finset Cell)
    (hL : L ⊆ ((Finset.Icc (0 : ℤ) 3) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v)) :
    ∃ S : Finset Cell,
      S ⊆ ((Finset.Icc (0 : ℤ) 7) ×ˢ (Finset.Icc (0 : ℤ) 8)).image (· + (v - (2,2))) ∧
      ((Finset.Icc (0 : ℤ) 3) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v) ∩ S = L ∧
      finiteStep^[4] S = ∅ := by
  exact FC3LifeBox.extinction_box45 v L hL

/-- For a nonempty live set, a matching 17 × 17 extension can avoid every positive return. -/
theorem finite_attack_box55 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ ((Finset.Icc (0 : ℤ) 4) ×ˢ (Finset.Icc (0 : ℤ) 4)).image (· + v))
    (hL : L ⊆ W) (hne : L.Nonempty) :
    ∃ S : Finset Cell,
      S ⊆ ((Finset.Icc (0 : ℤ) 16) ×ˢ (Finset.Icc (0 : ℤ) 16)).image (· + (v - (6,6))) ∧
      W ∩ S = L ∧ finiteStep^[5] S = ∅ ∧
      ∀ u : ℕ, 0 < u → W ∩ finiteStep^[u] S ≠ L := by
  exact FC3LifeBox.finite_attack_box55 v W L hW hL hne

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
  exact FC3LifeBox.no_superstable_separated V W L live free sep

end Mathoverflow132687
