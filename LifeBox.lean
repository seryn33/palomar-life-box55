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

public import LifeCover
public import LifeExtinction

/-!
# Superstable windows cannot fit in a five by five square

The quantitative statements give finite extensions of entire box fillings, with
two extra cells on each side and a common time by which the whole board is empty.
-/

public section

open Mathoverflow132687

namespace FC3LifeBox

theorem extinction_box44 (v : Cell) (L : Finset Cell) (hL : L ⊆ (box 4 4).image (· + v)) :
    ∃ S : Finset Cell, S ⊆ (box 8 8).image (· + (v - (2,2))) ∧
      (box 4 4).image (· + v) ∩ S = L ∧ finiteStep^[3] S = ∅ :=
  covers44.extinction v L hL

theorem extinction_box45 (v : Cell) (L : Finset Cell) (hL : L ⊆ (box 4 5).image (· + v)) :
    ∃ S : Finset Cell, S ⊆ (box 8 9).image (· + (v - (2,2))) ∧
      (box 4 5).image (· + v) ∩ S = L ∧ finiteStep^[4] S = ∅ :=
  covers45.extinction v L hL

theorem extinction_box55 (v : Cell) (L : Finset Cell) (hL : L ⊆ (box 5 5).image (· + v)) :
    ∃ S : Finset Cell, S ⊆ (box 9 9).image (· + (v - (2,2))) ∧
      (box 5 5).image (· + v) ∩ S = L ∧ finiteStep^[5] S = ∅ :=
  covers55.extinction v L hL

theorem no_superstable_in_box44 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ (box 4 4).image (· + v)) : ¬ IsSuperstable W L :=
  covers44.excludes v W L hW

theorem no_superstable_in_box34 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ (box 3 4).image (· + v)) : ¬ IsSuperstable W L :=
  no_superstable_in_box44 v W L (hW.trans (box_mono (by decide) le_rfl v))

theorem no_superstable_in_box43 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ (box 4 3).image (· + v)) : ¬ IsSuperstable W L :=
  no_superstable_in_box44 v W L (hW.trans (box_mono le_rfl (by decide) v))

theorem no_superstable_in_box55 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ (box 5 5).image (· + v)) : ¬ IsSuperstable W L :=
  covers55.excludes v W L hW

theorem no_superstable_in_box45 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ (box 4 5).image (· + v)) : ¬ IsSuperstable W L :=
  covers45.excludes v W L hW

theorem no_superstable_in_box54 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ (box 5 4).image (· + v)) : ¬ IsSuperstable W L :=
  no_superstable_in_box55 v W L (hW.trans (box_mono le_rfl (by decide) v))

theorem witness_outside_box55 {W L : Finset Cell} (hs : IsSuperstable W L) (v : Cell) :
    ¬ W ⊆ (box 5 5).image (· + v) :=
  fun hw => no_superstable_in_box55 v W L hw hs

end FC3LifeBox
