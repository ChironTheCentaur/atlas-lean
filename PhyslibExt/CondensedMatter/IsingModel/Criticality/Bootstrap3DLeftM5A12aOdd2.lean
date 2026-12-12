/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A12aCore

/-!
# Mixed Odd Chunk 2 for `[0.5105,0.512]x[1.18,1.185]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5a_12a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_12a_od3_0 :
    m5a_12a_odBoxOk 3
      ⟨64, 65, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_1 :
    m5a_12a_odBoxOk 3
      ⟨65, 66, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_2 :
    m5a_12a_odBoxOk 3
      ⟨33, 34, 8, 36, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_3 :
    m5a_12a_odBoxOk 3
      ⟨68, 69, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_4 :
    m5a_12a_odBoxOk 3
      ⟨69, 70, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_5 :
    m5a_12a_odBoxOk 3
      ⟨70, 71, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_6 :
    m5a_12a_odBoxOk 3
      ⟨71, 72, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_7 :
    m5a_12a_odBoxOk 3
      ⟨144, 145, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_8 :
    m5a_12a_odBoxOk 3
      ⟨145, 146, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_9 :
    m5a_12a_odBoxOk 3
      ⟨146, 147, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_10 :
    m5a_12a_odBoxOk 3
      ⟨147, 148, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_11 :
    m5a_12a_odBoxOk 3
      ⟨74, 75, 16, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_12 :
    m5a_12a_odBoxOk 3
      ⟨75, 76, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_13 :
    m5a_12a_odBoxOk 3
      ⟨76, 77, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_14 :
    m5a_12a_odBoxOk 3
      ⟨77, 78, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_15 :
    m5a_12a_odBoxOk 3
      ⟨78, 79, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_16 :
    m5a_12a_odBoxOk 3
      ⟨79, 80, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_17 :
    m5a_12a_odBoxOk 3
      ⟨80, 81, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_18 :
    m5a_12a_odBoxOk 3
      ⟨81, 82, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_19 :
    m5a_12a_odBoxOk 3
      ⟨41, 42, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_20 :
    m5a_12a_odBoxOk 3
      ⟨42, 43, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_21 :
    m5a_12a_odBoxOk 3
      ⟨43, 44, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_22 :
    m5a_12a_odBoxOk 3
      ⟨44, 45, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_23 :
    m5a_12a_odBoxOk 3
      ⟨45, 46, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_24 :
    m5a_12a_odBoxOk 3
      ⟨46, 47, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_25 :
    m5a_12a_odBoxOk 3
      ⟨47, 48, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_26 :
    m5a_12a_odBoxOk 3
      ⟨48, 49, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_27 :
    m5a_12a_odBoxOk 3
      ⟨49, 50, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_28 :
    m5a_12a_odBoxOk 3
      ⟨50, 51, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_29 :
    m5a_12a_odBoxOk 3
      ⟨51, 52, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_30 :
    m5a_12a_odBoxOk 3
      ⟨52, 53, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_31 :
    m5a_12a_odBoxOk 3
      ⟨53, 54, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_32 :
    m5a_12a_odBoxOk 3
      ⟨54, 55, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_33 :
    m5a_12a_odBoxOk 3
      ⟨55, 56, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_34 :
    m5a_12a_odBoxOk 3
      ⟨56, 57, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_35 :
    m5a_12a_odBoxOk 3
      ⟨57, 58, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_36 :
    m5a_12a_odBoxOk 3
      ⟨58, 59, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_37 :
    m5a_12a_odBoxOk 3
      ⟨59, 60, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_38 :
    m5a_12a_odBoxOk 3
      ⟨60, 61, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_39 :
    m5a_12a_odBoxOk 3
      ⟨61, 62, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_40 :
    m5a_12a_odBoxOk 3
      ⟨31, 32, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_41 :
    m5a_12a_odBoxOk 3
      ⟨32, 33, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_42 :
    m5a_12a_odBoxOk 3
      ⟨33, 34, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_43 :
    m5a_12a_odBoxOk 3
      ⟨34, 35, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_44 :
    m5a_12a_odBoxOk 3
      ⟨35, 36, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_45 :
    m5a_12a_odBoxOk 3
      ⟨36, 37, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_46 :
    m5a_12a_odBoxOk 3
      ⟨37, 38, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_47 :
    m5a_12a_odBoxOk 3
      ⟨19, 20, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_48 :
    m5a_12a_odBoxOk 3
      ⟨20, 21, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_49 :
    m5a_12a_odBoxOk 3
      ⟨21, 22, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_50 :
    m5a_12a_odBoxOk 3
      ⟨22, 23, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_51 :
    m5a_12a_odBoxOk 3
      ⟨23, 24, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_52 :
    m5a_12a_odBoxOk 3
      ⟨12, 13, 1, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_53 :
    m5a_12a_odBoxOk 3
      ⟨13, 14, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_54 :
    m5a_12a_odBoxOk 3
      ⟨14, 15, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_55 :
    m5a_12a_odBoxOk 3
      ⟨15, 16, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_56 :
    m5a_12a_odBoxOk 3
      ⟨16, 17, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_57 :
    m5a_12a_odBoxOk 3
      ⟨17, 18, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_58 :
    m5a_12a_odBoxOk 3
      ⟨18, 20, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_59 :
    m5a_12a_odBoxOk 3
      ⟨20, 22, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_60 :
    m5a_12a_odBoxOk 3
      ⟨22, 24, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_61 :
    m5a_12a_odBoxOk 3
      ⟨24, 26, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_62 :
    m5a_12a_odBoxOk 3
      ⟨26, 28, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_63 :
    m5a_12a_odBoxOk 3
      ⟨28, 30, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_64 :
    m5a_12a_odBoxOk 3
      ⟨30, 34, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_65 :
    m5a_12a_odBoxOk 3
      ⟨34, 38, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od3_66 :
    m5a_12a_odBoxOk 3
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 3
      40 1 4 1 m5a_12a_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od3_66 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
