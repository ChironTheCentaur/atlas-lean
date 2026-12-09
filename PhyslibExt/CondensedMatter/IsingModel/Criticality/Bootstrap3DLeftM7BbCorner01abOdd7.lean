/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner01abCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.515]x[1.3575,1.359375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7bbco_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_01ab_od7_0 :
    m7bbco_01ab_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_1 :
    m7bbco_01ab_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_2 :
    m7bbco_01ab_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_3 :
    m7bbco_01ab_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_4 :
    m7bbco_01ab_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_5 :
    m7bbco_01ab_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_6 :
    m7bbco_01ab_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_7 :
    m7bbco_01ab_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_8 :
    m7bbco_01ab_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_9 :
    m7bbco_01ab_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_10 :
    m7bbco_01ab_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_11 :
    m7bbco_01ab_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_12 :
    m7bbco_01ab_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_13 :
    m7bbco_01ab_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_14 :
    m7bbco_01ab_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_15 :
    m7bbco_01ab_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_16 :
    m7bbco_01ab_odBoxOk 7
      ⟨561, 562, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_17 :
    m7bbco_01ab_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_18 :
    m7bbco_01ab_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_19 :
    m7bbco_01ab_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_20 :
    m7bbco_01ab_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_21 :
    m7bbco_01ab_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_22 :
    m7bbco_01ab_odBoxOk 7
      ⟨567, 568, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_23 :
    m7bbco_01ab_odBoxOk 7
      ⟨284, 285, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_24 :
    m7bbco_01ab_odBoxOk 7
      ⟨285, 286, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_25 :
    m7bbco_01ab_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_26 :
    m7bbco_01ab_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_27 :
    m7bbco_01ab_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_28 :
    m7bbco_01ab_odBoxOk 7
      ⟨289, 291, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_29 :
    m7bbco_01ab_odBoxOk 7
      ⟨291, 293, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_30 :
    m7bbco_01ab_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_31 :
    m7bbco_01ab_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_32 :
    m7bbco_01ab_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_33 :
    m7bbco_01ab_odBoxOk 7
      ⟨299, 303, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_34 :
    m7bbco_01ab_odBoxOk 7
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_35 :
    m7bbco_01ab_odBoxOk 7
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_36 :
    m7bbco_01ab_odBoxOk 7
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_37 :
    m7bbco_01ab_odBoxOk 7
      ⟨315, 319, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_38 :
    m7bbco_01ab_odBoxOk 7
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_39 :
    m7bbco_01ab_odBoxOk 7
      ⟨323, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_40 :
    m7bbco_01ab_odBoxOk 7
      ⟨331, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_41 :
    m7bbco_01ab_odBoxOk 7
      ⟨339, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_42 :
    m7bbco_01ab_odBoxOk 7
      ⟨347, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_43 :
    m7bbco_01ab_odBoxOk 7
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_44 :
    m7bbco_01ab_odBoxOk 7
      ⟨363, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_45 :
    m7bbco_01ab_odBoxOk 7
      ⟨371, 387, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_46 :
    m7bbco_01ab_odBoxOk 7
      ⟨387, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_47 :
    m7bbco_01ab_odBoxOk 7
      ⟨403, 419, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_48 :
    m7bbco_01ab_odBoxOk 7
      ⟨419, 435, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_49 :
    m7bbco_01ab_odBoxOk 7
      ⟨435, 451, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_50 :
    m7bbco_01ab_odBoxOk 7
      ⟨451, 467, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_51 :
    m7bbco_01ab_odBoxOk 7
      ⟨467, 483, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_52 :
    m7bbco_01ab_odBoxOk 7
      ⟨483, 499, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_53 :
    m7bbco_01ab_odBoxOk 7
      ⟨499, 531, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_54 :
    m7bbco_01ab_odBoxOk 7
      ⟨531, 563, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_55 :
    m7bbco_01ab_odBoxOk 7
      ⟨563, 595, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_56 :
    m7bbco_01ab_odBoxOk 7
      ⟨595, 627, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_57 :
    m7bbco_01ab_odBoxOk 7
      ⟨627, 659, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_58 :
    m7bbco_01ab_odBoxOk 7
      ⟨659, 691, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_59 :
    m7bbco_01ab_odBoxOk 7
      ⟨691, 723, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_60 :
    m7bbco_01ab_odBoxOk 7
      ⟨723, 755, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_61 :
    m7bbco_01ab_odBoxOk 7
      ⟨755, 787, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_62 :
    m7bbco_01ab_odBoxOk 7
      ⟨787, 851, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_63 :
    m7bbco_01ab_odBoxOk 7
      ⟨851, 915, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_64 :
    m7bbco_01ab_odBoxOk 7
      ⟨915, 979, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_65 :
    m7bbco_01ab_odBoxOk 7
      ⟨979, 1043, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_66 :
    m7bbco_01ab_odBoxOk 7
      ⟨1043, 1107, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_67 :
    m7bbco_01ab_odBoxOk 7
      ⟨1107, 1171, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_68 :
    m7bbco_01ab_odBoxOk 7
      ⟨1171, 1235, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_69 :
    m7bbco_01ab_odBoxOk 7
      ⟨1235, 1299, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_70 :
    m7bbco_01ab_odBoxOk 7
      ⟨1299, 1363, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_71 :
    m7bbco_01ab_odBoxOk 7
      ⟨1363, 1491, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od7_72 :
    m7bbco_01ab_odBoxOk 7
      ⟨1491, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbco_01ab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_pPos m7bbco_01ab_pNeg m7bbco_01ab_pPosCol m7bbco_01ab_pNegCol
      4114 4120 10860 10875 8000 7
      48 1 8 1 m7bbco_01ab_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od7_72 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
