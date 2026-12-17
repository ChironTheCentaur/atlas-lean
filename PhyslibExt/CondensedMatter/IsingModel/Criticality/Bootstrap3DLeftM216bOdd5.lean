/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bCore

/-!
# Mixed Odd Continuum Chunk 5 for `[0.5045, 0.5060] x [1.17125, 1.1775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `lm216b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm216b_od5_0 :
    lm216b_odBoxOk 5 ⟨48, 49, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm216b_od5_1 :
    lm216b_odBoxOk 5 ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm216b_od5_2 :
    lm216b_odBoxOk 5 ⟨100, 101, 16, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm216b_od5_3 :
    lm216b_odBoxOk 5 ⟨101, 102, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm216b_od5_4 :
    lm216b_odBoxOk 5 ⟨102, 103, 16, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm216b_od5_5 :
    lm216b_odBoxOk 5 ⟨103, 104, 16, 34, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm216b_od5_6 :
    lm216b_odBoxOk 5 ⟨208, 209, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_7 :
    lm216b_odBoxOk 5 ⟨209, 210, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_8 :
    lm216b_odBoxOk 5 ⟨210, 211, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_9 :
    lm216b_odBoxOk 5 ⟨211, 213, 32, 34, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_10 :
    lm216b_odBoxOk 5 ⟨213, 215, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_11 :
    lm216b_odBoxOk 5 ⟨215, 217, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_12 :
    lm216b_odBoxOk 5 ⟨217, 221, 32, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_13 :
    lm216b_odBoxOk 5 ⟨221, 225, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_14 :
    lm216b_odBoxOk 5 ⟨225, 229, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_15 :
    lm216b_odBoxOk 5 ⟨229, 233, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_16 :
    lm216b_odBoxOk 5 ⟨233, 237, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_17 :
    lm216b_odBoxOk 5 ⟨237, 245, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_18 :
    lm216b_odBoxOk 5 ⟨245, 253, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_19 :
    lm216b_odBoxOk 5 ⟨253, 261, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_20 :
    lm216b_odBoxOk 5 ⟨261, 269, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_21 :
    lm216b_odBoxOk 5 ⟨269, 277, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_22 :
    lm216b_odBoxOk 5 ⟨277, 285, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_23 :
    lm216b_odBoxOk 5 ⟨285, 293, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_24 :
    lm216b_odBoxOk 5 ⟨293, 301, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_25 :
    lm216b_odBoxOk 5 ⟨301, 317, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_26 :
    lm216b_odBoxOk 5 ⟨317, 333, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_27 :
    lm216b_odBoxOk 5 ⟨333, 349, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_28 :
    lm216b_odBoxOk 5 ⟨349, 365, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_29 :
    lm216b_odBoxOk 5 ⟨365, 381, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_30 :
    lm216b_odBoxOk 5 ⟨381, 397, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_31 :
    lm216b_odBoxOk 5 ⟨397, 413, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_32 :
    lm216b_odBoxOk 5 ⟨413, 445, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_33 :
    lm216b_odBoxOk 5 ⟨445, 477, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_34 :
    lm216b_odBoxOk 5 ⟨477, 509, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_35 :
    lm216b_odBoxOk 5 ⟨509, 541, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_36 :
    lm216b_odBoxOk 5 ⟨541, 573, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_37 :
    lm216b_odBoxOk 5 ⟨573, 605, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_38 :
    lm216b_odBoxOk 5 ⟨605, 669, 32, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_39 :
    lm216b_odBoxOk 5 ⟨669, 733, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_40 :
    lm216b_odBoxOk 5 ⟨733, 797, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_41 :
    lm216b_odBoxOk 5 ⟨797, 861, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_42 :
    lm216b_odBoxOk 5 ⟨861, 925, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_43 :
    lm216b_odBoxOk 5 ⟨925, 989, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_44 :
    lm216b_odBoxOk 5 ⟨989, 1053, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_45 :
    lm216b_odBoxOk 5 ⟨1053, 1181, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od5_46 :
    lm216b_odBoxOk 5 ⟨1181, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm216b_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_pPos lm216b_pNeg
      lm216b_pPosCol lm216b_pNegCol 2018 2024 4685 4710 4000 5
      40 1 6 1 lm216b_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od5_46 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
