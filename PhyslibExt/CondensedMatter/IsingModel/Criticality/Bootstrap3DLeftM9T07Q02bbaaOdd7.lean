/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q02bbaaCore

/-!
# Mixed Odd Chunk 7 for `[0.51675,0.516875]x[1.3975,1.39775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t07q_02bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_02bbaa_od7_0 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_1 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨129, 131, 16, 40, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_2 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨131, 133, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_3 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_4 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_5 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_6 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_7 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_8 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_9 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_10 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_11 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_12 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨558, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_13 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨559, 560, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_14 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨560, 561, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_15 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨561, 562, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_16 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨562, 563, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_17 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨563, 564, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_18 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨564, 565, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_19 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_20 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_21 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨567, 569, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_22 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨569, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_23 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_24 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨573, 575, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_25 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨575, 579, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_26 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨579, 583, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_27 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨583, 587, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_28 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_29 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_30 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨595, 603, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_31 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨603, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_32 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_33 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_34 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_35 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨635, 643, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_36 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨643, 651, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_37 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨651, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_38 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨667, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_39 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨683, 699, 64, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_40 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨699, 715, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_41 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨715, 731, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_42 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨731, 747, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_43 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨747, 763, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_44 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨763, 779, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_45 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨779, 795, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_46 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨795, 811, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_47 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨811, 827, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_48 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨827, 843, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_49 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨843, 875, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_50 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨875, 907, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_51 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨907, 939, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_52 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨939, 971, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_53 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨971, 1003, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_54 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1003, 1035, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_55 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1035, 1067, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_56 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1067, 1099, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_57 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1099, 1131, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_58 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1131, 1163, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_59 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1163, 1195, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_60 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1195, 1227, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_61 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1227, 1259, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_62 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1259, 1291, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_63 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1291, 1323, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_64 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1323, 1355, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_65 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1355, 1387, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_66 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1387, 1451, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_67 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1451, 1515, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_68 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1515, 1579, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_69 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1579, 1643, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_70 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1643, 1707, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_71 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1707, 1771, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_72 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1771, 1835, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_73 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1835, 1899, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_74 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1899, 1963, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_75 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨1963, 2027, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_76 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨2027, 2091, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_77 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨2091, 2155, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_78 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨2155, 2219, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_79 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨2219, 2283, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_80 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨2283, 2347, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_81 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨2347, 2475, 64, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_82 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨2475, 2603, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_83 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨2603, 2731, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_84 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨2731, 2859, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_85 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨5718, 5931, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_86 :
    m9t07q_02bbaa_odBoxOk 7
      ⟨5931, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02bbaa_pPos m9t07q_02bbaa_pNeg m9t07q_02bbaa_pPosCol m9t07q_02bbaa_pNegCol
      4134 4135 11180 11182 8000 7
      48 1
      1195 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02bbaa_pPos m9t07q_02bbaa_pNeg m9t07q_02bbaa_pPosCol m9t07q_02bbaa_pNegCol
      4134 4135 11180 11182 8000 7
      48 1
      8 1 (m9t07q_02bbaa_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_59 <|
  hr
private theorem m9t07q_02bbaa_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02bbaa_pPos m9t07q_02bbaa_pNeg m9t07q_02bbaa_pPosCol m9t07q_02bbaa_pNegCol
      4134 4135 11180 11182 8000 7
      48 1
      1195 64 m9t07q_02bbaa_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od7_86 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_02bbaa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02bbaa_pPos m9t07q_02bbaa_pNeg m9t07q_02bbaa_pPosCol m9t07q_02bbaa_pNegCol
      4134 4135 11180 11182 8000 7
      48 1
      8 1 m9t07q_02bbaa_od7_boxes = true :=
  m9t07q_02bbaa_od7_ok_s0 <|
  m9t07q_02bbaa_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
