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

public import LifeOrbits

/-!
# One certificate for every assignment with a given boundary key

Seventeen independent bits in a lane, together with the eight fixed bits,
recover every prescribed cell. No orbit size or counting assumption is used.
-/

@[expose] public section

namespace FC3LifeBox

private def remaining (f : ℕ → ℕ → Bool) (i : ℕ) : Bool :=
  [f 0 0, f 0 2, f 0 4, f 1 1, f 1 2, f 1 3, f 2 0, f 2 1, f 2 2, f 2 3,
   f 2 4, f 3 1, f 3 2, f 3 3, f 4 0, f 4 2, f 4 4][i]?.getD false

set_option maxHeartbeats 3000000 in
private theorem read_key (f : ℕ → ℕ → Bool) :
    (key55 f).testBit 0 = f 0 1 ∧ (key55 f).testBit 1 = f 0 3 ∧
    (key55 f).testBit 2 = f 1 0 ∧ (key55 f).testBit 3 = f 1 4 ∧
    (key55 f).testBit 4 = f 3 0 ∧ (key55 f).testBit 5 = f 3 4 ∧
    (key55 f).testBit 6 = f 4 1 ∧ (key55 f).testBit 7 = f 4 3 := by
  unfold key55
  generalize f 0 1 = A, f 0 3 = B, f 1 0 = C, f 1 4 = D,
    f 3 0 = E, f 3 4 = F, f 4 1 = G, f 4 3 = H
  revert A B C D E F G H
  decide +kernel

private theorem recover (f : ℕ → ℕ → Bool) (x y : ℕ) (hx : x < 5) (hy : y < 5) :
    (if pos55 x y < 17 then remaining f (pos55 x y)
      else (key55 f).testBit (pos55 x y - 17)) = f x y := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := read_key f
  interval_cases x <;> interval_cases y <;> first | rfl | assumption

def KeyCovers (b : ℕ) : Prop := ∀ f : ℕ → ℕ → Bool, key55 f = b → Goal55 f

theorem check_key (b : ℕ) (h : Checked 5 5 5 17 b pos55) :
    KeyCovers b := by
  intro f hf v
  obtain ⟨j, hj, he⟩ := exists_bits (remaining f) 17
  obtain ⟨d,q,i,hi,heq,halo,hc⟩ := h j hj
  refine ⟨lane 5 5 i v (fill 5 5 d q pos55 halo), ?_, fun _ => lane_support _,
    lane_extinct hc v i hi⟩
  intro x y hx hy
  rw [lane_start _ _ _ _ _ _ _ _ hi x y hx hy, heq, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hj]
  rw [← hf]
  convert recover f x y hx hy using 1
  split
  · exact he _ ‹_›
  · rfl

end FC3LifeBox
