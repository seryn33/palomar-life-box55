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

public import LifeSymmetry

/-!
# Reducing the five by five square by its eight symmetries

The eight non-central, non-corner sites along the boundary form one orbit.
We fix their values up to symmetry, leaving the other seventeen bits free.
-/

@[expose] public section

namespace FC3LifeBox

/-- The selected sites in lexicographic order, least significant bit first. -/
def key55 (f : ℕ → ℕ → Bool) : ℕ :=
  (f 0 1).toNat + (f 0 3).toNat * 2 + (f 1 0).toNat * 4 + (f 1 4).toNat * 8 +
  (f 3 0).toNat * 16 + (f 3 4).toNat * 32 + (f 4 1).toNat * 64 + (f 4 3).toNat * 128

set_option maxHeartbeats 3000000 in
private theorem orbit55 (f : ℕ → ℕ → Bool) :
    ∃ s a b : Bool, key55 (orient s a b f) ∈ reps55 := by
  norm_num [Bool.exists_bool, key55, orient]
  generalize f 0 1 = A, f 0 3 = B, f 1 0 = C, f 1 4 = D,
    f 3 0 = E, f 3 4 = F, f 4 1 = G, f 4 3 = H
  revert A B C D E F G H
  decide +kernel

theorem from_reps (h : ∀ b ∈ reps55, ∀ f : ℕ → ℕ → Bool, key55 f = b → Goal55 f) :
    Covers 5 5 5 0 33554432 := by
  intro n _ _
  let f := fun x y => n.testBit (x * 5 + y)
  obtain ⟨s, a, b, hm⟩ := orbit55 f
  exact Goal55.of_orient (f := f) s a b (h _ hm _ rfl)

end FC3LifeBox
