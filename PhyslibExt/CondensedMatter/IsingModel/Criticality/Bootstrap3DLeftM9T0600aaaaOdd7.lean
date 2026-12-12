/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0600aaaaCore

/-!
# Mixed Odd Chunk 7 for `[0.515,0.515125]x[1.394,1.39425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t06_00aaaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_00aaaa_od7_0 :
    m9t06_00aaaa_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_1 :
    m9t06_00aaaa_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_2 :
    m9t06_00aaaa_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_3 :
    m9t06_00aaaa_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_4 :
    m9t06_00aaaa_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_5 :
    m9t06_00aaaa_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_6 :
    m9t06_00aaaa_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_7 :
    m9t06_00aaaa_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_8 :
    m9t06_00aaaa_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_9 :
    m9t06_00aaaa_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_10 :
    m9t06_00aaaa_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_11 :
    m9t06_00aaaa_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_12 :
    m9t06_00aaaa_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_13 :
    m9t06_00aaaa_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_14 :
    m9t06_00aaaa_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_15 :
    m9t06_00aaaa_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_16 :
    m9t06_00aaaa_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_17 :
    m9t06_00aaaa_odBoxOk 7
      ⟨565, 567, 64, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_18 :
    m9t06_00aaaa_odBoxOk 7
      ⟨567, 569, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_19 :
    m9t06_00aaaa_odBoxOk 7
      ⟨569, 571, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_20 :
    m9t06_00aaaa_odBoxOk 7
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_21 :
    m9t06_00aaaa_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_22 :
    m9t06_00aaaa_odBoxOk 7
      ⟨575, 579, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_23 :
    m9t06_00aaaa_odBoxOk 7
      ⟨579, 583, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_24 :
    m9t06_00aaaa_odBoxOk 7
      ⟨583, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_25 :
    m9t06_00aaaa_odBoxOk 7
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_26 :
    m9t06_00aaaa_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_27 :
    m9t06_00aaaa_odBoxOk 7
      ⟨595, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_28 :
    m9t06_00aaaa_odBoxOk 7
      ⟨599, 607, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_29 :
    m9t06_00aaaa_odBoxOk 7
      ⟨607, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_30 :
    m9t06_00aaaa_odBoxOk 7
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_31 :
    m9t06_00aaaa_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_32 :
    m9t06_00aaaa_odBoxOk 7
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_33 :
    m9t06_00aaaa_odBoxOk 7
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_34 :
    m9t06_00aaaa_odBoxOk 7
      ⟨647, 655, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_35 :
    m9t06_00aaaa_odBoxOk 7
      ⟨655, 671, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_36 :
    m9t06_00aaaa_odBoxOk 7
      ⟨671, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_37 :
    m9t06_00aaaa_odBoxOk 7
      ⟨687, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_38 :
    m9t06_00aaaa_odBoxOk 7
      ⟨703, 719, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_39 :
    m9t06_00aaaa_odBoxOk 7
      ⟨719, 735, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_40 :
    m9t06_00aaaa_odBoxOk 7
      ⟨735, 751, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_41 :
    m9t06_00aaaa_odBoxOk 7
      ⟨751, 767, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_42 :
    m9t06_00aaaa_odBoxOk 7
      ⟨767, 783, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_43 :
    m9t06_00aaaa_odBoxOk 7
      ⟨783, 799, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_44 :
    m9t06_00aaaa_odBoxOk 7
      ⟨799, 815, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_45 :
    m9t06_00aaaa_odBoxOk 7
      ⟨815, 831, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_46 :
    m9t06_00aaaa_odBoxOk 7
      ⟨831, 847, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_47 :
    m9t06_00aaaa_odBoxOk 7
      ⟨847, 863, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_48 :
    m9t06_00aaaa_odBoxOk 7
      ⟨863, 879, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_49 :
    m9t06_00aaaa_odBoxOk 7
      ⟨879, 911, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_50 :
    m9t06_00aaaa_odBoxOk 7
      ⟨911, 943, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_51 :
    m9t06_00aaaa_odBoxOk 7
      ⟨943, 975, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_52 :
    m9t06_00aaaa_odBoxOk 7
      ⟨975, 1007, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_53 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1007, 1039, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_54 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1039, 1071, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_55 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1071, 1103, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_56 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1103, 1135, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_57 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1135, 1167, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_58 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1167, 1199, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_59 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1199, 1231, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_60 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1231, 1263, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_61 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1263, 1295, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_62 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1295, 1327, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_63 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1327, 1359, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_64 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1359, 1391, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_65 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1391, 1423, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_66 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1423, 1455, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_67 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1455, 1519, 64, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_68 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1519, 1583, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_69 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1583, 1647, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_70 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1647, 1711, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_71 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1711, 1775, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_72 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1775, 1839, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_73 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1839, 1903, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_74 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1903, 1967, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_75 :
    m9t06_00aaaa_odBoxOk 7
      ⟨1967, 2031, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_76 :
    m9t06_00aaaa_odBoxOk 7
      ⟨2031, 2095, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_77 :
    m9t06_00aaaa_odBoxOk 7
      ⟨2095, 2159, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_78 :
    m9t06_00aaaa_odBoxOk 7
      ⟨2159, 2223, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_79 :
    m9t06_00aaaa_odBoxOk 7
      ⟨2223, 2287, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_80 :
    m9t06_00aaaa_odBoxOk 7
      ⟨2287, 2351, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_81 :
    m9t06_00aaaa_odBoxOk 7
      ⟨2351, 2479, 64, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_82 :
    m9t06_00aaaa_odBoxOk 7
      ⟨2479, 2607, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_83 :
    m9t06_00aaaa_odBoxOk 7
      ⟨2607, 2735, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_84 :
    m9t06_00aaaa_odBoxOk 7
      ⟨2735, 2863, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_85 :
    m9t06_00aaaa_odBoxOk 7
      ⟨5726, 5935, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_86 :
    m9t06_00aaaa_odBoxOk 7
      ⟨5935, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaaa_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaaa_pPos m9t06_00aaaa_pNeg m9t06_00aaaa_pPosCol m9t06_00aaaa_pNegCol
      4120 4121 11152 11154 8000 7
      48 1
      1231 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaaa_pPos m9t06_00aaaa_pNeg m9t06_00aaaa_pPosCol m9t06_00aaaa_pNegCol
      4120 4121 11152 11154 8000 7
      48 1
      8 1 (m9t06_00aaaa_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_59 <|
  hr
private theorem m9t06_00aaaa_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaaa_pPos m9t06_00aaaa_pNeg m9t06_00aaaa_pPosCol m9t06_00aaaa_pNegCol
      4120 4121 11152 11154 8000 7
      48 1
      1231 64 m9t06_00aaaa_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaaa_od7_86 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06_00aaaa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaaa_pPos m9t06_00aaaa_pNeg m9t06_00aaaa_pPosCol m9t06_00aaaa_pNegCol
      4120 4121 11152 11154 8000 7
      48 1
      8 1 m9t06_00aaaa_od7_boxes = true :=
  m9t06_00aaaa_od7_ok_s0 <|
  m9t06_00aaaa_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
