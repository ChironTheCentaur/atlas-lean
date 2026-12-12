/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR104bCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.515]x[1.36725,1.368]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7hr1_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_04b_od7_0 :
    m7hr1_04b_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_1 :
    m7hr1_04b_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_2 :
    m7hr1_04b_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_3 :
    m7hr1_04b_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_4 :
    m7hr1_04b_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_5 :
    m7hr1_04b_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_6 :
    m7hr1_04b_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_7 :
    m7hr1_04b_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_8 :
    m7hr1_04b_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_9 :
    m7hr1_04b_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_10 :
    m7hr1_04b_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_11 :
    m7hr1_04b_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_12 :
    m7hr1_04b_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_13 :
    m7hr1_04b_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_14 :
    m7hr1_04b_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_15 :
    m7hr1_04b_odBoxOk 7
      ⟨280, 281, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_16 :
    m7hr1_04b_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_17 :
    m7hr1_04b_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_18 :
    m7hr1_04b_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_19 :
    m7hr1_04b_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_20 :
    m7hr1_04b_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_21 :
    m7hr1_04b_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_22 :
    m7hr1_04b_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_23 :
    m7hr1_04b_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_24 :
    m7hr1_04b_odBoxOk 7
      ⟨285, 286, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_25 :
    m7hr1_04b_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_26 :
    m7hr1_04b_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_27 :
    m7hr1_04b_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_28 :
    m7hr1_04b_odBoxOk 7
      ⟨289, 291, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_29 :
    m7hr1_04b_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_30 :
    m7hr1_04b_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_31 :
    m7hr1_04b_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_32 :
    m7hr1_04b_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_33 :
    m7hr1_04b_odBoxOk 7
      ⟨299, 303, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_34 :
    m7hr1_04b_odBoxOk 7
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_35 :
    m7hr1_04b_odBoxOk 7
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_36 :
    m7hr1_04b_odBoxOk 7
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_37 :
    m7hr1_04b_odBoxOk 7
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_38 :
    m7hr1_04b_odBoxOk 7
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_39 :
    m7hr1_04b_odBoxOk 7
      ⟨323, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_40 :
    m7hr1_04b_odBoxOk 7
      ⟨331, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_41 :
    m7hr1_04b_odBoxOk 7
      ⟨339, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_42 :
    m7hr1_04b_odBoxOk 7
      ⟨347, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_43 :
    m7hr1_04b_odBoxOk 7
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_44 :
    m7hr1_04b_odBoxOk 7
      ⟨363, 371, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_45 :
    m7hr1_04b_odBoxOk 7
      ⟨371, 379, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_46 :
    m7hr1_04b_odBoxOk 7
      ⟨379, 395, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_47 :
    m7hr1_04b_odBoxOk 7
      ⟨395, 411, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_48 :
    m7hr1_04b_odBoxOk 7
      ⟨411, 427, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_49 :
    m7hr1_04b_odBoxOk 7
      ⟨427, 443, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_50 :
    m7hr1_04b_odBoxOk 7
      ⟨443, 459, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_51 :
    m7hr1_04b_odBoxOk 7
      ⟨459, 475, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_52 :
    m7hr1_04b_odBoxOk 7
      ⟨475, 491, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_53 :
    m7hr1_04b_odBoxOk 7
      ⟨491, 507, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_54 :
    m7hr1_04b_odBoxOk 7
      ⟨507, 539, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_55 :
    m7hr1_04b_odBoxOk 7
      ⟨539, 571, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_56 :
    m7hr1_04b_odBoxOk 7
      ⟨571, 603, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_57 :
    m7hr1_04b_odBoxOk 7
      ⟨603, 635, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_58 :
    m7hr1_04b_odBoxOk 7
      ⟨635, 667, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_59 :
    m7hr1_04b_odBoxOk 7
      ⟨667, 699, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_60 :
    m7hr1_04b_odBoxOk 7
      ⟨699, 731, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_61 :
    m7hr1_04b_odBoxOk 7
      ⟨731, 763, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_62 :
    m7hr1_04b_odBoxOk 7
      ⟨763, 795, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_63 :
    m7hr1_04b_odBoxOk 7
      ⟨795, 827, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_64 :
    m7hr1_04b_odBoxOk 7
      ⟨827, 891, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_65 :
    m7hr1_04b_odBoxOk 7
      ⟨891, 955, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_66 :
    m7hr1_04b_odBoxOk 7
      ⟨955, 1019, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_67 :
    m7hr1_04b_odBoxOk 7
      ⟨1019, 1083, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_68 :
    m7hr1_04b_odBoxOk 7
      ⟨1083, 1147, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_69 :
    m7hr1_04b_odBoxOk 7
      ⟨1147, 1211, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_70 :
    m7hr1_04b_odBoxOk 7
      ⟨1211, 1275, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_71 :
    m7hr1_04b_odBoxOk 7
      ⟨1275, 1339, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_72 :
    m7hr1_04b_odBoxOk 7
      ⟨1339, 1403, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_73 :
    m7hr1_04b_odBoxOk 7
      ⟨1403, 1531, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_04b_od7_74 :
    m7hr1_04b_odBoxOk 7
      ⟨1531, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7hr1_04b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04b_pPos m7hr1_04b_pNeg m7hr1_04b_pPosCol m7hr1_04b_pNegCol
      2057 2060 5469 5472 4000 7
      48 1 8 1 m7hr1_04b_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_04b_od7_74 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
