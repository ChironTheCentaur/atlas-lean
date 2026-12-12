/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A12bCore

/-!
# Mixed Odd Chunk 2 for `[0.5105,0.512]x[1.185,1.19]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5a_12b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_12b_od3_0 :
    m5a_12b_odBoxOk 3
      ⟨64, 65, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_1 :
    m5a_12b_odBoxOk 3
      ⟨65, 66, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_2 :
    m5a_12b_odBoxOk 3
      ⟨33, 34, 8, 36, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_3 :
    m5a_12b_odBoxOk 3
      ⟨68, 69, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_4 :
    m5a_12b_odBoxOk 3
      ⟨69, 70, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_5 :
    m5a_12b_odBoxOk 3
      ⟨70, 71, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_6 :
    m5a_12b_odBoxOk 3
      ⟨71, 72, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_7 :
    m5a_12b_odBoxOk 3
      ⟨144, 145, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_8 :
    m5a_12b_odBoxOk 3
      ⟨145, 146, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_9 :
    m5a_12b_odBoxOk 3
      ⟨146, 147, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_10 :
    m5a_12b_odBoxOk 3
      ⟨147, 148, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_11 :
    m5a_12b_odBoxOk 3
      ⟨148, 149, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_12 :
    m5a_12b_odBoxOk 3
      ⟨149, 151, 32, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_13 :
    m5a_12b_odBoxOk 3
      ⟨151, 153, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_14 :
    m5a_12b_odBoxOk 3
      ⟨153, 155, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_15 :
    m5a_12b_odBoxOk 3
      ⟨155, 157, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_16 :
    m5a_12b_odBoxOk 3
      ⟨157, 159, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_17 :
    m5a_12b_odBoxOk 3
      ⟨159, 161, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_18 :
    m5a_12b_odBoxOk 3
      ⟨161, 163, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_19 :
    m5a_12b_odBoxOk 3
      ⟨163, 167, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_20 :
    m5a_12b_odBoxOk 3
      ⟨167, 171, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_21 :
    m5a_12b_odBoxOk 3
      ⟨171, 175, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_22 :
    m5a_12b_odBoxOk 3
      ⟨175, 179, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_23 :
    m5a_12b_odBoxOk 3
      ⟨179, 183, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_24 :
    m5a_12b_odBoxOk 3
      ⟨183, 187, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_25 :
    m5a_12b_odBoxOk 3
      ⟨187, 191, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_26 :
    m5a_12b_odBoxOk 3
      ⟨191, 195, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_27 :
    m5a_12b_odBoxOk 3
      ⟨195, 199, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_28 :
    m5a_12b_odBoxOk 3
      ⟨199, 203, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_29 :
    m5a_12b_odBoxOk 3
      ⟨203, 207, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_30 :
    m5a_12b_odBoxOk 3
      ⟨207, 211, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_31 :
    m5a_12b_odBoxOk 3
      ⟨211, 215, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_32 :
    m5a_12b_odBoxOk 3
      ⟨215, 219, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_33 :
    m5a_12b_odBoxOk 3
      ⟨219, 223, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_34 :
    m5a_12b_odBoxOk 3
      ⟨223, 227, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_35 :
    m5a_12b_odBoxOk 3
      ⟨227, 231, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_36 :
    m5a_12b_odBoxOk 3
      ⟨231, 235, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_37 :
    m5a_12b_odBoxOk 3
      ⟨235, 239, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_38 :
    m5a_12b_odBoxOk 3
      ⟨239, 243, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_39 :
    m5a_12b_odBoxOk 3
      ⟨243, 247, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_40 :
    m5a_12b_odBoxOk 3
      ⟨247, 255, 32, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_41 :
    m5a_12b_odBoxOk 3
      ⟨255, 263, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_42 :
    m5a_12b_odBoxOk 3
      ⟨263, 271, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_43 :
    m5a_12b_odBoxOk 3
      ⟨271, 279, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_44 :
    m5a_12b_odBoxOk 3
      ⟨279, 287, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_45 :
    m5a_12b_odBoxOk 3
      ⟨287, 295, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_46 :
    m5a_12b_odBoxOk 3
      ⟨295, 303, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_47 :
    m5a_12b_odBoxOk 3
      ⟨303, 319, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_48 :
    m5a_12b_odBoxOk 3
      ⟨319, 335, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_49 :
    m5a_12b_odBoxOk 3
      ⟨335, 351, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_50 :
    m5a_12b_odBoxOk 3
      ⟨351, 367, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_51 :
    m5a_12b_odBoxOk 3
      ⟨367, 383, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_52 :
    m5a_12b_odBoxOk 3
      ⟨383, 415, 32, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_53 :
    m5a_12b_odBoxOk 3
      ⟨415, 447, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_54 :
    m5a_12b_odBoxOk 3
      ⟨447, 479, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_55 :
    m5a_12b_odBoxOk 3
      ⟨479, 511, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_56 :
    m5a_12b_odBoxOk 3
      ⟨511, 543, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_57 :
    m5a_12b_odBoxOk 3
      ⟨543, 575, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_58 :
    m5a_12b_odBoxOk 3
      ⟨575, 639, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_59 :
    m5a_12b_odBoxOk 3
      ⟨639, 703, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_60 :
    m5a_12b_odBoxOk 3
      ⟨703, 767, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_61 :
    m5a_12b_odBoxOk 3
      ⟨767, 831, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_62 :
    m5a_12b_odBoxOk 3
      ⟨831, 895, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_63 :
    m5a_12b_odBoxOk 3
      ⟨895, 959, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_64 :
    m5a_12b_odBoxOk 3
      ⟨959, 1087, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_65 :
    m5a_12b_odBoxOk 3
      ⟨1087, 1215, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12b_od3_66 :
    m5a_12b_odBoxOk 3
      ⟨1215, 1280, 32, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12b_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12b_pPos m5a_12b_pNeg m5a_12b_pPosCol m5a_12b_pNegCol
      1021 1024 2370 2380 2000 3
      40 1 4 1 m5a_12b_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12b_od3_66 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
