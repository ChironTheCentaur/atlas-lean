/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06abbCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.515]x[1.335938,1.336875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7bblo_06abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06abb_od7_0 :
    m7bblo_06abb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_1 :
    m7bblo_06abb_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_2 :
    m7bblo_06abb_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_3 :
    m7bblo_06abb_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_4 :
    m7bblo_06abb_odBoxOk 7
      ⟨133, 134, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_5 :
    m7bblo_06abb_odBoxOk 7
      ⟨134, 135, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_6 :
    m7bblo_06abb_odBoxOk 7
      ⟨135, 136, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_7 :
    m7bblo_06abb_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_8 :
    m7bblo_06abb_odBoxOk 7
      ⟨273, 274, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_9 :
    m7bblo_06abb_odBoxOk 7
      ⟨274, 275, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_10 :
    m7bblo_06abb_odBoxOk 7
      ⟨275, 276, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_11 :
    m7bblo_06abb_odBoxOk 7
      ⟨276, 277, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_12 :
    m7bblo_06abb_odBoxOk 7
      ⟨554, 555, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_13 :
    m7bblo_06abb_odBoxOk 7
      ⟨555, 556, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_14 :
    m7bblo_06abb_odBoxOk 7
      ⟨556, 557, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_15 :
    m7bblo_06abb_odBoxOk 7
      ⟨557, 558, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_16 :
    m7bblo_06abb_odBoxOk 7
      ⟨558, 559, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_17 :
    m7bblo_06abb_odBoxOk 7
      ⟨559, 560, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_18 :
    m7bblo_06abb_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_19 :
    m7bblo_06abb_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_20 :
    m7bblo_06abb_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_21 :
    m7bblo_06abb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_22 :
    m7bblo_06abb_odBoxOk 7
      ⟨282, 283, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_23 :
    m7bblo_06abb_odBoxOk 7
      ⟨283, 284, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_24 :
    m7bblo_06abb_odBoxOk 7
      ⟨284, 285, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_25 :
    m7bblo_06abb_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_26 :
    m7bblo_06abb_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_27 :
    m7bblo_06abb_odBoxOk 7
      ⟨287, 289, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_28 :
    m7bblo_06abb_odBoxOk 7
      ⟨289, 291, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_29 :
    m7bblo_06abb_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_30 :
    m7bblo_06abb_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_31 :
    m7bblo_06abb_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_32 :
    m7bblo_06abb_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_33 :
    m7bblo_06abb_odBoxOk 7
      ⟨299, 303, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_34 :
    m7bblo_06abb_odBoxOk 7
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_35 :
    m7bblo_06abb_odBoxOk 7
      ⟨307, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_36 :
    m7bblo_06abb_odBoxOk 7
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_37 :
    m7bblo_06abb_odBoxOk 7
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_38 :
    m7bblo_06abb_odBoxOk 7
      ⟨319, 327, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_39 :
    m7bblo_06abb_odBoxOk 7
      ⟨327, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_40 :
    m7bblo_06abb_odBoxOk 7
      ⟨335, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_41 :
    m7bblo_06abb_odBoxOk 7
      ⟨343, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_42 :
    m7bblo_06abb_odBoxOk 7
      ⟨351, 359, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_43 :
    m7bblo_06abb_odBoxOk 7
      ⟨359, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_44 :
    m7bblo_06abb_odBoxOk 7
      ⟨367, 383, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_45 :
    m7bblo_06abb_odBoxOk 7
      ⟨383, 399, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_46 :
    m7bblo_06abb_odBoxOk 7
      ⟨399, 415, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_47 :
    m7bblo_06abb_odBoxOk 7
      ⟨415, 431, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_48 :
    m7bblo_06abb_odBoxOk 7
      ⟨431, 447, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_49 :
    m7bblo_06abb_odBoxOk 7
      ⟨447, 463, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_50 :
    m7bblo_06abb_odBoxOk 7
      ⟨463, 479, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_51 :
    m7bblo_06abb_odBoxOk 7
      ⟨479, 511, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_52 :
    m7bblo_06abb_odBoxOk 7
      ⟨511, 543, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_53 :
    m7bblo_06abb_odBoxOk 7
      ⟨543, 575, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_54 :
    m7bblo_06abb_odBoxOk 7
      ⟨575, 607, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_55 :
    m7bblo_06abb_odBoxOk 7
      ⟨607, 639, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_56 :
    m7bblo_06abb_odBoxOk 7
      ⟨639, 671, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_57 :
    m7bblo_06abb_odBoxOk 7
      ⟨671, 703, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_58 :
    m7bblo_06abb_odBoxOk 7
      ⟨703, 767, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_59 :
    m7bblo_06abb_odBoxOk 7
      ⟨767, 831, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_60 :
    m7bblo_06abb_odBoxOk 7
      ⟨831, 895, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_61 :
    m7bblo_06abb_odBoxOk 7
      ⟨895, 959, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_62 :
    m7bblo_06abb_odBoxOk 7
      ⟨959, 1023, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_63 :
    m7bblo_06abb_odBoxOk 7
      ⟨1023, 1087, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_64 :
    m7bblo_06abb_odBoxOk 7
      ⟨1087, 1151, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_65 :
    m7bblo_06abb_odBoxOk 7
      ⟨1151, 1279, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_66 :
    m7bblo_06abb_odBoxOk 7
      ⟨1279, 1407, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_67 :
    m7bblo_06abb_odBoxOk 7
      ⟨1407, 1535, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od7_68 :
    m7bblo_06abb_odBoxOk 7
      ⟨1535, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_06abb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 7
      48 1 8 1 m7bblo_06abb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od7_68 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
