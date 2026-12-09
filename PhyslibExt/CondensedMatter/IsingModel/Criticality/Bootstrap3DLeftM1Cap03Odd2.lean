/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Core

/-!
# Mixed Odd Continuum Chunk 2 for `[0.501875, 0.5030] x [1.1185, 1.1290]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm1Cap03` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap03_od2_0 :
    lm1Cap03_odBoxOk 2 ⟨48, 49, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_1 :
    lm1Cap03_odBoxOk 2 ⟨49, 50, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_2 :
    lm1Cap03_odBoxOk 2 ⟨50, 51, 16, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_3 :
    lm1Cap03_odBoxOk 2 ⟨102, 103, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_4 :
    lm1Cap03_odBoxOk 2 ⟨103, 104, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_5 :
    lm1Cap03_odBoxOk 2 ⟨104, 105, 32, 37, 14, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_6 :
    lm1Cap03_odBoxOk 2 ⟨105, 106, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_7 :
    lm1Cap03_odBoxOk 2 ⟨53, 54, 16, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_8 :
    lm1Cap03_odBoxOk 2 ⟨54, 55, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_9 :
    lm1Cap03_odBoxOk 2 ⟨55, 56, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_10 :
    lm1Cap03_odBoxOk 2 ⟨56, 57, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_11 :
    lm1Cap03_odBoxOk 2 ⟨57, 58, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_12 :
    lm1Cap03_odBoxOk 2 ⟨58, 59, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_13 :
    lm1Cap03_odBoxOk 2 ⟨59, 60, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_14 :
    lm1Cap03_odBoxOk 2 ⟨30, 31, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_15 :
    lm1Cap03_odBoxOk 2 ⟨31, 32, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_16 :
    lm1Cap03_odBoxOk 2 ⟨32, 33, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_17 :
    lm1Cap03_odBoxOk 2 ⟨33, 34, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_18 :
    lm1Cap03_odBoxOk 2 ⟨34, 35, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_19 :
    lm1Cap03_odBoxOk 2 ⟨35, 36, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_20 :
    lm1Cap03_odBoxOk 2 ⟨36, 37, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_21 :
    lm1Cap03_odBoxOk 2 ⟨74, 75, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_22 :
    lm1Cap03_odBoxOk 2 ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_23 :
    lm1Cap03_odBoxOk 2 ⟨76, 77, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_24 :
    lm1Cap03_odBoxOk 2 ⟨77, 78, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_25 :
    lm1Cap03_odBoxOk 2 ⟨78, 79, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_26 :
    lm1Cap03_odBoxOk 2 ⟨79, 80, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_27 :
    lm1Cap03_odBoxOk 2 ⟨80, 81, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_28 :
    lm1Cap03_odBoxOk 2 ⟨81, 82, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_29 :
    lm1Cap03_odBoxOk 2 ⟨82, 83, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_30 :
    lm1Cap03_odBoxOk 2 ⟨83, 84, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_31 :
    lm1Cap03_odBoxOk 2 ⟨42, 43, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_32 :
    lm1Cap03_odBoxOk 2 ⟨43, 44, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_33 :
    lm1Cap03_odBoxOk 2 ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_34 :
    lm1Cap03_odBoxOk 2 ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_35 :
    lm1Cap03_odBoxOk 2 ⟨46, 47, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_36 :
    lm1Cap03_odBoxOk 2 ⟨47, 49, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_37 :
    lm1Cap03_odBoxOk 2 ⟨49, 51, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_38 :
    lm1Cap03_odBoxOk 2 ⟨51, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_39 :
    lm1Cap03_odBoxOk 2 ⟨53, 55, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_40 :
    lm1Cap03_odBoxOk 2 ⟨55, 57, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_41 :
    lm1Cap03_odBoxOk 2 ⟨57, 59, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_42 :
    lm1Cap03_odBoxOk 2 ⟨59, 63, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_43 :
    lm1Cap03_odBoxOk 2 ⟨63, 67, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_44 :
    lm1Cap03_odBoxOk 2 ⟨67, 71, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_45 :
    lm1Cap03_odBoxOk 2 ⟨71, 75, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_46 :
    lm1Cap03_odBoxOk 2 ⟨75, 79, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_47 :
    lm1Cap03_odBoxOk 2 ⟨79, 83, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_48 :
    lm1Cap03_odBoxOk 2 ⟨83, 87, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_49 :
    lm1Cap03_odBoxOk 2 ⟨87, 95, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_50 :
    lm1Cap03_odBoxOk 2 ⟨95, 103, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_51 :
    lm1Cap03_odBoxOk 2 ⟨103, 111, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_52 :
    lm1Cap03_odBoxOk 2 ⟨111, 119, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_53 :
    lm1Cap03_odBoxOk 2 ⟨119, 127, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_54 :
    lm1Cap03_odBoxOk 2 ⟨127, 135, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_55 :
    lm1Cap03_odBoxOk 2 ⟨135, 143, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_56 :
    lm1Cap03_odBoxOk 2 ⟨143, 151, 8, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_57 :
    lm1Cap03_odBoxOk 2 ⟨151, 159, 8, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_58 :
    lm1Cap03_odBoxOk 2 ⟨159, 175, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_59 :
    lm1Cap03_odBoxOk 2 ⟨175, 191, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_60 :
    lm1Cap03_odBoxOk 2 ⟨191, 207, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_61 :
    lm1Cap03_odBoxOk 2 ⟨207, 223, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_62 :
    lm1Cap03_odBoxOk 2 ⟨223, 239, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_63 :
    lm1Cap03_odBoxOk 2 ⟨239, 255, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_64 :
    lm1Cap03_odBoxOk 2 ⟨255, 271, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_65 :
    lm1Cap03_odBoxOk 2 ⟨271, 287, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_66 :
    lm1Cap03_odBoxOk 2 ⟨287, 303, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap03_od2_67 :
    lm1Cap03_odBoxOk 2 ⟨303, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap03_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_pPos lm1Cap03_pNeg
      lm1Cap03_pPosCol lm1Cap03_pNegCol 4015 4024 8948 9032 8000 2
      40 1 3 1 lm1Cap03_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_od2_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
