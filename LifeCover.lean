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

public import LifeData
public import LifeKey

/-!
# From checked exterior words to coverage on the entire lattice
-/

public section

namespace FC3LifeBox

private theorem toCovers {n m t k b : ℕ}
    (h : Checked n m t k b (fun x y => x*m+y)) : Covers n m t (b * 2 ^ k) (2 ^ k) := by
  intro a hlo hhi
  obtain ⟨d,q,i,hi,he,halo,hc⟩ := h (a - b * 2 ^ k) (by omega)
  exact check_sound n m t d q halo hc a (by omega) (by omega)

theorem covers44 : Covers 4 4 3 0 65536 :=
  toCovers cert44

theorem covers45 : Covers 4 5 4 0 1048576 :=
  toCovers cert45

theorem covers55 : Covers 5 5 5 0 33554432 :=
  from_reps fun b hb => check_key b (cert55 b hb)

end FC3LifeBox
