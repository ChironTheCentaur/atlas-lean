/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B19bCore

/-!
# Mixed Odd Chunk 3 for `[0.5105,0.512]x[1.2475,1.25]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5b_19b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_19b_od3_0 :
    m5b_19b_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_1 :
    m5b_19b_odBoxOk 3
      ⟨130, 131, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_2 :
    m5b_19b_odBoxOk 3
      ⟨131, 132, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_3 :
    m5b_19b_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_4 :
    m5b_19b_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_5 :
    m5b_19b_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_6 :
    m5b_19b_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_7 :
    m5b_19b_odBoxOk 3
      ⟨136, 137, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_8 :
    m5b_19b_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_9 :
    m5b_19b_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_10 :
    m5b_19b_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_11 :
    m5b_19b_odBoxOk 3
      ⟨277, 278, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_12 :
    m5b_19b_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_13 :
    m5b_19b_odBoxOk 3
      ⟨558, 559, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_14 :
    m5b_19b_odBoxOk 3
      ⟨559, 560, 128, 44, 19, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_15 :
    m5b_19b_odBoxOk 3
      ⟨560, 561, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_16 :
    m5b_19b_odBoxOk 3
      ⟨561, 562, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_17 :
    m5b_19b_odBoxOk 3
      ⟨562, 563, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_18 :
    m5b_19b_odBoxOk 3
      ⟨563, 564, 128, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_19 :
    m5b_19b_odBoxOk 3
      ⟨564, 565, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_20 :
    m5b_19b_odBoxOk 3
      ⟨565, 566, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_21 :
    m5b_19b_odBoxOk 3
      ⟨566, 567, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_22 :
    m5b_19b_odBoxOk 3
      ⟨567, 568, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_23 :
    m5b_19b_odBoxOk 3
      ⟨568, 569, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_24 :
    m5b_19b_odBoxOk 3
      ⟨569, 571, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_25 :
    m5b_19b_odBoxOk 3
      ⟨571, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_26 :
    m5b_19b_odBoxOk 3
      ⟨573, 575, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_27 :
    m5b_19b_odBoxOk 3
      ⟨575, 577, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_28 :
    m5b_19b_odBoxOk 3
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_29 :
    m5b_19b_odBoxOk 3
      ⟨579, 581, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_30 :
    m5b_19b_odBoxOk 3
      ⟨581, 583, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_31 :
    m5b_19b_odBoxOk 3
      ⟨583, 585, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_32 :
    m5b_19b_odBoxOk 3
      ⟨585, 587, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_33 :
    m5b_19b_odBoxOk 3
      ⟨587, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_34 :
    m5b_19b_odBoxOk 3
      ⟨591, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_35 :
    m5b_19b_odBoxOk 3
      ⟨595, 599, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_36 :
    m5b_19b_odBoxOk 3
      ⟨599, 603, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_37 :
    m5b_19b_odBoxOk 3
      ⟨603, 607, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_38 :
    m5b_19b_odBoxOk 3
      ⟨607, 611, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_39 :
    m5b_19b_odBoxOk 3
      ⟨611, 615, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_40 :
    m5b_19b_odBoxOk 3
      ⟨615, 619, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_41 :
    m5b_19b_odBoxOk 3
      ⟨619, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_42 :
    m5b_19b_odBoxOk 3
      ⟨627, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_43 :
    m5b_19b_odBoxOk 3
      ⟨635, 643, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_44 :
    m5b_19b_odBoxOk 3
      ⟨643, 651, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_45 :
    m5b_19b_odBoxOk 3
      ⟨651, 659, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_46 :
    m5b_19b_odBoxOk 3
      ⟨659, 667, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_47 :
    m5b_19b_odBoxOk 3
      ⟨667, 675, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_48 :
    m5b_19b_odBoxOk 3
      ⟨675, 683, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_49 :
    m5b_19b_odBoxOk 3
      ⟨683, 691, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_50 :
    m5b_19b_odBoxOk 3
      ⟨691, 699, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_51 :
    m5b_19b_odBoxOk 3
      ⟨699, 715, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_52 :
    m5b_19b_odBoxOk 3
      ⟨715, 731, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_53 :
    m5b_19b_odBoxOk 3
      ⟨731, 747, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_54 :
    m5b_19b_odBoxOk 3
      ⟨747, 763, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_55 :
    m5b_19b_odBoxOk 3
      ⟨763, 779, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_56 :
    m5b_19b_odBoxOk 3
      ⟨779, 795, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_57 :
    m5b_19b_odBoxOk 3
      ⟨795, 811, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_58 :
    m5b_19b_odBoxOk 3
      ⟨811, 827, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_59 :
    m5b_19b_odBoxOk 3
      ⟨827, 843, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_60 :
    m5b_19b_odBoxOk 3
      ⟨843, 859, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_61 :
    m5b_19b_odBoxOk 3
      ⟨859, 875, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_62 :
    m5b_19b_odBoxOk 3
      ⟨875, 891, 128, 42, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_63 :
    m5b_19b_odBoxOk 3
      ⟨891, 923, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_64 :
    m5b_19b_odBoxOk 3
      ⟨923, 955, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_65 :
    m5b_19b_odBoxOk 3
      ⟨955, 987, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_66 :
    m5b_19b_odBoxOk 3
      ⟨987, 1019, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_67 :
    m5b_19b_odBoxOk 3
      ⟨1019, 1051, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_68 :
    m5b_19b_odBoxOk 3
      ⟨1051, 1083, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_69 :
    m5b_19b_odBoxOk 3
      ⟨1083, 1115, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_70 :
    m5b_19b_odBoxOk 3
      ⟨1115, 1147, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_71 :
    m5b_19b_odBoxOk 3
      ⟨1147, 1179, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_72 :
    m5b_19b_odBoxOk 3
      ⟨1179, 1211, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_73 :
    m5b_19b_odBoxOk 3
      ⟨1211, 1243, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_74 :
    m5b_19b_odBoxOk 3
      ⟨1243, 1275, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_75 :
    m5b_19b_odBoxOk 3
      ⟨1275, 1339, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_76 :
    m5b_19b_odBoxOk 3
      ⟨1339, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_77 :
    m5b_19b_odBoxOk 3
      ⟨1403, 1467, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_78 :
    m5b_19b_odBoxOk 3
      ⟨1467, 1531, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_79 :
    m5b_19b_odBoxOk 3
      ⟨1531, 1595, 128, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_80 :
    m5b_19b_odBoxOk 3
      ⟨1595, 1659, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_81 :
    m5b_19b_odBoxOk 3
      ⟨1659, 1723, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_82 :
    m5b_19b_odBoxOk 3
      ⟨1723, 1787, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_83 :
    m5b_19b_odBoxOk 3
      ⟨1787, 1851, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_84 :
    m5b_19b_odBoxOk 3
      ⟨1851, 1915, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_85 :
    m5b_19b_odBoxOk 3
      ⟨1915, 1979, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_86 :
    m5b_19b_odBoxOk 3
      ⟨1979, 2043, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_87 :
    m5b_19b_odBoxOk 3
      ⟨2043, 2171, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_88 :
    m5b_19b_odBoxOk 3
      ⟨2171, 2299, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_89 :
    m5b_19b_odBoxOk 3
      ⟨2299, 2427, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_90 :
    m5b_19b_odBoxOk 3
      ⟨2427, 2555, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_91 :
    m5b_19b_odBoxOk 3
      ⟨2555, 2683, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_92 :
    m5b_19b_odBoxOk 3
      ⟨2683, 2811, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_93 :
    m5b_19b_odBoxOk 3
      ⟨2811, 2939, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_94 :
    m5b_19b_odBoxOk 3
      ⟨2939, 3067, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_95 :
    m5b_19b_odBoxOk 3
      ⟨3067, 3195, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_96 :
    m5b_19b_odBoxOk 3
      ⟨3195, 3323, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_97 :
    m5b_19b_odBoxOk 3
      ⟨3323, 3451, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_98 :
    m5b_19b_odBoxOk 3
      ⟨3451, 3579, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_99 :
    m5b_19b_odBoxOk 3
      ⟨3579, 3835, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_100 :
    m5b_19b_odBoxOk 3
      ⟨3835, 4091, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_101 :
    m5b_19b_odBoxOk 3
      ⟨4091, 4347, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_102 :
    m5b_19b_odBoxOk 3
      ⟨4347, 4603, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_103 :
    m5b_19b_odBoxOk 3
      ⟨4603, 4859, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_104 :
    m5b_19b_odBoxOk 3
      ⟨4859, 5115, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_105 :
    m5b_19b_odBoxOk 3
      ⟨5115, 5371, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_106 :
    m5b_19b_odBoxOk 3
      ⟨5371, 5627, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_107 :
    m5b_19b_odBoxOk 3
      ⟨5627, 5883, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_108 :
    m5b_19b_odBoxOk 3
      ⟨5883, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 3
      48 1
      843 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 3
      48 1
      4 1 (m5b_19b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_59 <|
  hr
private theorem m5b_19b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 3
      48 1
      843 128 m5b_19b_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od3_108 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_19b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 3
      48 1
      4 1 m5b_19b_od3_boxes = true :=
  m5b_19b_od3_ok_s0 <|
  m5b_19b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
