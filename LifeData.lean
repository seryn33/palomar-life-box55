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

public import LifeCalc
meta import LifeWitness

/-!
# Checked extinction certificates

The generator proposes only the exterior columns. Each proposition is checked
by reduction in the kernel, with the assignments reconstructed by LifeCalc.
The 5 × 5 proof uses one batch per boundary key. The 4 × 4 and 4 × 5 proofs
retain the sharper three- and four-tick bounds.
-/

namespace FC3LifeBox

set_option maxHeartbeats 2000000

public theorem cert44 : Certified 4 4 3 16 0 (fun x y => x*4+y) :=
  ⟨halo% 4 4 3 16 0, by decide +kernel⟩

public theorem cert45_0 : Certified 4 5 4 17 0 (fun x y => x*5+y) :=
  ⟨halo% 4 5 4 17 0, by decide +kernel⟩

public theorem cert45_1 : Certified 4 5 4 17 1 (fun x y => x*5+y) :=
  ⟨halo% 4 5 4 17 1, by decide +kernel⟩

public theorem cert45_2 : Certified 4 5 4 17 2 (fun x y => x*5+y) :=
  ⟨halo% 4 5 4 17 2, by decide +kernel⟩

public theorem cert45_3 : Certified 4 5 4 17 3 (fun x y => x*5+y) :=
  ⟨halo% 4 5 4 17 3, by decide +kernel⟩

public theorem cert45_4 : Certified 4 5 4 17 4 (fun x y => x*5+y) :=
  ⟨halo% 4 5 4 17 4, by decide +kernel⟩

public theorem cert45_5 : Certified 4 5 4 17 5 (fun x y => x*5+y) :=
  ⟨halo% 4 5 4 17 5, by decide +kernel⟩

public theorem cert45_6 : Certified 4 5 4 17 6 (fun x y => x*5+y) :=
  ⟨halo% 4 5 4 17 6, by decide +kernel⟩

public theorem cert45_7 : Certified 4 5 4 17 7 (fun x y => x*5+y) :=
  ⟨halo% 4 5 4 17 7, by decide +kernel⟩

private theorem batch0 : Certified 5 5 5 17 0 pos55 :=
  ⟨halo% 5 5 5 17 0, by decide +kernel⟩

private theorem batch1 : Certified 5 5 5 17 1 pos55 :=
  ⟨halo% 5 5 5 17 1, by decide +kernel⟩

private theorem batch3 : Certified 5 5 5 17 3 pos55 :=
  ⟨halo% 5 5 5 17 3, by decide +kernel⟩

private theorem batch5 : Certified 5 5 5 17 5 pos55 :=
  ⟨halo% 5 5 5 17 5, by decide +kernel⟩

private theorem batch6 : Certified 5 5 5 17 6 pos55 :=
  ⟨halo% 5 5 5 17 6, by decide +kernel⟩

private theorem batch7 : Certified 5 5 5 17 7 pos55 :=
  ⟨halo% 5 5 5 17 7, by decide +kernel⟩

private theorem batch12 : Certified 5 5 5 17 12 pos55 :=
  ⟨halo% 5 5 5 17 12, by decide +kernel⟩

private theorem batch13 : Certified 5 5 5 17 13 pos55 :=
  ⟨halo% 5 5 5 17 13, by decide +kernel⟩

private theorem batch15 : Certified 5 5 5 17 15 pos55 :=
  ⟨halo% 5 5 5 17 15, by decide +kernel⟩

private theorem batch18 : Certified 5 5 5 17 18 pos55 :=
  ⟨halo% 5 5 5 17 18, by decide +kernel⟩

private theorem batch19 : Certified 5 5 5 17 19 pos55 :=
  ⟨halo% 5 5 5 17 19, by decide +kernel⟩

private theorem batch23 : Certified 5 5 5 17 23 pos55 :=
  ⟨halo% 5 5 5 17 23, by decide +kernel⟩

private theorem batch24 : Certified 5 5 5 17 24 pos55 :=
  ⟨halo% 5 5 5 17 24, by decide +kernel⟩

private theorem batch25 : Certified 5 5 5 17 25 pos55 :=
  ⟨halo% 5 5 5 17 25, by decide +kernel⟩

private theorem batch26 : Certified 5 5 5 17 26 pos55 :=
  ⟨halo% 5 5 5 17 26, by decide +kernel⟩

private theorem batch27 : Certified 5 5 5 17 27 pos55 :=
  ⟨halo% 5 5 5 17 27, by decide +kernel⟩

private theorem batch28 : Certified 5 5 5 17 28 pos55 :=
  ⟨halo% 5 5 5 17 28, by decide +kernel⟩

private theorem batch29 : Certified 5 5 5 17 29 pos55 :=
  ⟨halo% 5 5 5 17 29, by decide +kernel⟩

private theorem batch30 : Certified 5 5 5 17 30 pos55 :=
  ⟨halo% 5 5 5 17 30, by decide +kernel⟩

private theorem batch31 : Certified 5 5 5 17 31 pos55 :=
  ⟨halo% 5 5 5 17 31, by decide +kernel⟩

private theorem batch49 : Certified 5 5 5 17 49 pos55 :=
  ⟨halo% 5 5 5 17 49, by decide +kernel⟩

private theorem batch51 : Certified 5 5 5 17 51 pos55 :=
  ⟨halo% 5 5 5 17 51, by decide +kernel⟩

private theorem batch53 : Certified 5 5 5 17 53 pos55 :=
  ⟨halo% 5 5 5 17 53, by decide +kernel⟩

private theorem batch54 : Certified 5 5 5 17 54 pos55 :=
  ⟨halo% 5 5 5 17 54, by decide +kernel⟩

private theorem batch55 : Certified 5 5 5 17 55 pos55 :=
  ⟨halo% 5 5 5 17 55, by decide +kernel⟩

private theorem batch60 : Certified 5 5 5 17 60 pos55 :=
  ⟨halo% 5 5 5 17 60, by decide +kernel⟩

private theorem batch61 : Certified 5 5 5 17 61 pos55 :=
  ⟨halo% 5 5 5 17 61, by decide +kernel⟩

private theorem batch63 : Certified 5 5 5 17 63 pos55 :=
  ⟨halo% 5 5 5 17 63, by decide +kernel⟩

private theorem batch77 : Certified 5 5 5 17 77 pos55 :=
  ⟨halo% 5 5 5 17 77, by decide +kernel⟩

private theorem batch78 : Certified 5 5 5 17 78 pos55 :=
  ⟨halo% 5 5 5 17 78, by decide +kernel⟩

private theorem batch79 : Certified 5 5 5 17 79 pos55 :=
  ⟨halo% 5 5 5 17 79, by decide +kernel⟩

private theorem batch90 : Certified 5 5 5 17 90 pos55 :=
  ⟨halo% 5 5 5 17 90, by decide +kernel⟩

private theorem batch91 : Certified 5 5 5 17 91 pos55 :=
  ⟨halo% 5 5 5 17 91, by decide +kernel⟩

private theorem batch95 : Certified 5 5 5 17 95 pos55 :=
  ⟨halo% 5 5 5 17 95, by decide +kernel⟩

private theorem batch102 : Certified 5 5 5 17 102 pos55 :=
  ⟨halo% 5 5 5 17 102, by decide +kernel⟩

private theorem batch103 : Certified 5 5 5 17 103 pos55 :=
  ⟨halo% 5 5 5 17 103, by decide +kernel⟩

private theorem batch109 : Certified 5 5 5 17 109 pos55 :=
  ⟨halo% 5 5 5 17 109, by decide +kernel⟩

private theorem batch111 : Certified 5 5 5 17 111 pos55 :=
  ⟨halo% 5 5 5 17 111, by decide +kernel⟩

private theorem batch123 : Certified 5 5 5 17 123 pos55 :=
  ⟨halo% 5 5 5 17 123, by decide +kernel⟩

private theorem batch125 : Certified 5 5 5 17 125 pos55 :=
  ⟨halo% 5 5 5 17 125, by decide +kernel⟩

private theorem batch126 : Certified 5 5 5 17 126 pos55 :=
  ⟨halo% 5 5 5 17 126, by decide +kernel⟩

private theorem batch127 : Certified 5 5 5 17 127 pos55 :=
  ⟨halo% 5 5 5 17 127, by decide +kernel⟩

private theorem batch255 : Certified 5 5 5 17 255 pos55 :=
  ⟨halo% 5 5 5 17 255, by decide +kernel⟩

public theorem cert55 : ∀ b ∈ reps55, Certified 5 5 5 17 b pos55 := by
  simp only [reps55, List.forall_mem_cons]
  exact ⟨batch0, batch1, batch3, batch5, batch6, batch7, batch12, batch13, batch15,
    batch18, batch19, batch23, batch24, batch25, batch26, batch27, batch28, batch29,
    batch30, batch31, batch49, batch51, batch53, batch54, batch55, batch60, batch61,
    batch63, batch77, batch78, batch79, batch90, batch91, batch95, batch102, batch103,
    batch109, batch111, batch123, batch125, batch126, batch127, batch255, fun _ h => nomatch h⟩

end FC3LifeBox
