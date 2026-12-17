/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304bbabbCore

/-!
# Mixed Odd Chunk 7 for `[0.516875,0.517]x[1.388125,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t03_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_04bbabb_od7_0 :
    m9t03_04bbabb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_1 :
    m9t03_04bbabb_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_2 :
    m9t03_04bbabb_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_3 :
    m9t03_04bbabb_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_4 :
    m9t03_04bbabb_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_5 :
    m9t03_04bbabb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_6 :
    m9t03_04bbabb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_7 :
    m9t03_04bbabb_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_8 :
    m9t03_04bbabb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_9 :
    m9t03_04bbabb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_10 :
    m9t03_04bbabb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_11 :
    m9t03_04bbabb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_12 :
    m9t03_04bbabb_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_13 :
    m9t03_04bbabb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_14 :
    m9t03_04bbabb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_15 :
    m9t03_04bbabb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_16 :
    m9t03_04bbabb_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_17 :
    m9t03_04bbabb_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_18 :
    m9t03_04bbabb_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_19 :
    m9t03_04bbabb_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_20 :
    m9t03_04bbabb_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_21 :
    m9t03_04bbabb_odBoxOk 7
      ⟨285, 286, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_22 :
    m9t03_04bbabb_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_23 :
    m9t03_04bbabb_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_24 :
    m9t03_04bbabb_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_25 :
    m9t03_04bbabb_odBoxOk 7
      ⟨289, 291, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_26 :
    m9t03_04bbabb_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_27 :
    m9t03_04bbabb_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_28 :
    m9t03_04bbabb_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_29 :
    m9t03_04bbabb_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_30 :
    m9t03_04bbabb_odBoxOk 7
      ⟨299, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_31 :
    m9t03_04bbabb_odBoxOk 7
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_32 :
    m9t03_04bbabb_odBoxOk 7
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_33 :
    m9t03_04bbabb_odBoxOk 7
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_34 :
    m9t03_04bbabb_odBoxOk 7
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_35 :
    m9t03_04bbabb_odBoxOk 7
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_36 :
    m9t03_04bbabb_odBoxOk 7
      ⟨323, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_37 :
    m9t03_04bbabb_odBoxOk 7
      ⟨331, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_38 :
    m9t03_04bbabb_odBoxOk 7
      ⟨339, 347, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_39 :
    m9t03_04bbabb_odBoxOk 7
      ⟨347, 355, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_40 :
    m9t03_04bbabb_odBoxOk 7
      ⟨355, 363, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_41 :
    m9t03_04bbabb_odBoxOk 7
      ⟨363, 371, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_42 :
    m9t03_04bbabb_odBoxOk 7
      ⟨371, 379, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_43 :
    m9t03_04bbabb_odBoxOk 7
      ⟨379, 387, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_44 :
    m9t03_04bbabb_odBoxOk 7
      ⟨387, 395, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_45 :
    m9t03_04bbabb_odBoxOk 7
      ⟨395, 411, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_46 :
    m9t03_04bbabb_odBoxOk 7
      ⟨411, 427, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_47 :
    m9t03_04bbabb_odBoxOk 7
      ⟨427, 443, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_48 :
    m9t03_04bbabb_odBoxOk 7
      ⟨443, 459, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_49 :
    m9t03_04bbabb_odBoxOk 7
      ⟨459, 475, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_50 :
    m9t03_04bbabb_odBoxOk 7
      ⟨475, 491, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_51 :
    m9t03_04bbabb_odBoxOk 7
      ⟨491, 507, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_52 :
    m9t03_04bbabb_odBoxOk 7
      ⟨507, 523, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_53 :
    m9t03_04bbabb_odBoxOk 7
      ⟨523, 539, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_54 :
    m9t03_04bbabb_odBoxOk 7
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_55 :
    m9t03_04bbabb_odBoxOk 7
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_56 :
    m9t03_04bbabb_odBoxOk 7
      ⟨571, 587, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_57 :
    m9t03_04bbabb_odBoxOk 7
      ⟨587, 603, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_58 :
    m9t03_04bbabb_odBoxOk 7
      ⟨603, 619, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_59 :
    m9t03_04bbabb_odBoxOk 7
      ⟨619, 635, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_60 :
    m9t03_04bbabb_odBoxOk 7
      ⟨635, 667, 32, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_61 :
    m9t03_04bbabb_odBoxOk 7
      ⟨667, 699, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_62 :
    m9t03_04bbabb_odBoxOk 7
      ⟨699, 731, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_63 :
    m9t03_04bbabb_odBoxOk 7
      ⟨731, 763, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_64 :
    m9t03_04bbabb_odBoxOk 7
      ⟨763, 795, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_65 :
    m9t03_04bbabb_odBoxOk 7
      ⟨795, 827, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_66 :
    m9t03_04bbabb_odBoxOk 7
      ⟨827, 859, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_67 :
    m9t03_04bbabb_odBoxOk 7
      ⟨859, 891, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_68 :
    m9t03_04bbabb_odBoxOk 7
      ⟨891, 923, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_69 :
    m9t03_04bbabb_odBoxOk 7
      ⟨923, 955, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_70 :
    m9t03_04bbabb_odBoxOk 7
      ⟨955, 987, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_71 :
    m9t03_04bbabb_odBoxOk 7
      ⟨987, 1019, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_72 :
    m9t03_04bbabb_odBoxOk 7
      ⟨1019, 1051, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_73 :
    m9t03_04bbabb_odBoxOk 7
      ⟨1051, 1115, 32, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_74 :
    m9t03_04bbabb_odBoxOk 7
      ⟨1115, 1179, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_75 :
    m9t03_04bbabb_odBoxOk 7
      ⟨1179, 1243, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_76 :
    m9t03_04bbabb_odBoxOk 7
      ⟨1243, 1307, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_77 :
    m9t03_04bbabb_odBoxOk 7
      ⟨1307, 1371, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_78 :
    m9t03_04bbabb_odBoxOk 7
      ⟨1371, 1435, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_79 :
    m9t03_04bbabb_odBoxOk 7
      ⟨2870, 2971, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_80 :
    m9t03_04bbabb_odBoxOk 7
      ⟨2971, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 7
      48 1
      635 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 7
      48 1
      8 1 (m9t03_04bbabb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_59 <|
  hr
private theorem m9t03_04bbabb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 7
      48 1
      635 32 m9t03_04bbabb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od7_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t03_04bbabb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 7
      48 1
      8 1 m9t03_04bbabb_od7_boxes = true :=
  m9t03_04bbabb_od7_ok_s0 <|
  m9t03_04bbabb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
