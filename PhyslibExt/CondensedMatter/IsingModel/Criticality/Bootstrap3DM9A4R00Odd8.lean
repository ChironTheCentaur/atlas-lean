/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A4R00Core

/-!
# Mixed Odd Chunk 8 for `[0.5165,0.517]x[1.36625,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9a4r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a4r_00_od8_0 :
    m9a4r_00_odBoxOk 8
      ⟨72, 73, 8, 39, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_1 :
    m9a4r_00_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_2 :
    m9a4r_00_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_3 :
    m9a4r_00_odBoxOk 8
      ⟨75, 76, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_4 :
    m9a4r_00_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_5 :
    m9a4r_00_odBoxOk 8
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_6 :
    m9a4r_00_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_7 :
    m9a4r_00_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_8 :
    m9a4r_00_odBoxOk 8
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_9 :
    m9a4r_00_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_10 :
    m9a4r_00_odBoxOk 8
      ⟨158, 159, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_11 :
    m9a4r_00_odBoxOk 8
      ⟨318, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_12 :
    m9a4r_00_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_13 :
    m9a4r_00_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_14 :
    m9a4r_00_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_15 :
    m9a4r_00_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_16 :
    m9a4r_00_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_17 :
    m9a4r_00_odBoxOk 8
      ⟨324, 325, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_18 :
    m9a4r_00_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_19 :
    m9a4r_00_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_20 :
    m9a4r_00_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_21 :
    m9a4r_00_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_22 :
    m9a4r_00_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_23 :
    m9a4r_00_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_24 :
    m9a4r_00_odBoxOk 8
      ⟨656, 657, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_25 :
    m9a4r_00_odBoxOk 8
      ⟨657, 658, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_26 :
    m9a4r_00_odBoxOk 8
      ⟨658, 659, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_27 :
    m9a4r_00_odBoxOk 8
      ⟨659, 660, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_28 :
    m9a4r_00_odBoxOk 8
      ⟨330, 331, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_29 :
    m9a4r_00_odBoxOk 8
      ⟨331, 332, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_30 :
    m9a4r_00_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_31 :
    m9a4r_00_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_32 :
    m9a4r_00_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_33 :
    m9a4r_00_odBoxOk 8
      ⟨335, 336, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_34 :
    m9a4r_00_odBoxOk 8
      ⟨336, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_35 :
    m9a4r_00_odBoxOk 8
      ⟨337, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_36 :
    m9a4r_00_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_37 :
    m9a4r_00_odBoxOk 8
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_38 :
    m9a4r_00_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_39 :
    m9a4r_00_odBoxOk 8
      ⟨345, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_40 :
    m9a4r_00_odBoxOk 8
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_41 :
    m9a4r_00_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_42 :
    m9a4r_00_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_43 :
    m9a4r_00_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_44 :
    m9a4r_00_odBoxOk 8
      ⟨355, 359, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_45 :
    m9a4r_00_odBoxOk 8
      ⟨359, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_46 :
    m9a4r_00_odBoxOk 8
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_47 :
    m9a4r_00_odBoxOk 8
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_48 :
    m9a4r_00_odBoxOk 8
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_49 :
    m9a4r_00_odBoxOk 8
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_50 :
    m9a4r_00_odBoxOk 8
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_51 :
    m9a4r_00_odBoxOk 8
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_52 :
    m9a4r_00_odBoxOk 8
      ⟨387, 391, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_53 :
    m9a4r_00_odBoxOk 8
      ⟨391, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_54 :
    m9a4r_00_odBoxOk 8
      ⟨395, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_55 :
    m9a4r_00_odBoxOk 8
      ⟨399, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_56 :
    m9a4r_00_odBoxOk 8
      ⟨403, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_57 :
    m9a4r_00_odBoxOk 8
      ⟨407, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_58 :
    m9a4r_00_odBoxOk 8
      ⟨411, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_59 :
    m9a4r_00_odBoxOk 8
      ⟨415, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_60 :
    m9a4r_00_odBoxOk 8
      ⟨419, 427, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_61 :
    m9a4r_00_odBoxOk 8
      ⟨427, 435, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_62 :
    m9a4r_00_odBoxOk 8
      ⟨435, 443, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_63 :
    m9a4r_00_odBoxOk 8
      ⟨443, 451, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_64 :
    m9a4r_00_odBoxOk 8
      ⟨451, 459, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_65 :
    m9a4r_00_odBoxOk 8
      ⟨459, 467, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_66 :
    m9a4r_00_odBoxOk 8
      ⟨467, 475, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_67 :
    m9a4r_00_odBoxOk 8
      ⟨475, 483, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_68 :
    m9a4r_00_odBoxOk 8
      ⟨483, 491, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_69 :
    m9a4r_00_odBoxOk 8
      ⟨491, 499, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_70 :
    m9a4r_00_odBoxOk 8
      ⟨499, 507, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_71 :
    m9a4r_00_odBoxOk 8
      ⟨507, 515, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_72 :
    m9a4r_00_odBoxOk 8
      ⟨515, 523, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_73 :
    m9a4r_00_odBoxOk 8
      ⟨523, 531, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_74 :
    m9a4r_00_odBoxOk 8
      ⟨531, 539, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_75 :
    m9a4r_00_odBoxOk 8
      ⟨539, 547, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_76 :
    m9a4r_00_odBoxOk 8
      ⟨547, 555, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_77 :
    m9a4r_00_odBoxOk 8
      ⟨555, 563, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_78 :
    m9a4r_00_odBoxOk 8
      ⟨563, 579, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_79 :
    m9a4r_00_odBoxOk 8
      ⟨579, 595, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_80 :
    m9a4r_00_odBoxOk 8
      ⟨595, 611, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_81 :
    m9a4r_00_odBoxOk 8
      ⟨611, 627, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_82 :
    m9a4r_00_odBoxOk 8
      ⟨627, 643, 32, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_83 :
    m9a4r_00_odBoxOk 8
      ⟨643, 659, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_84 :
    m9a4r_00_odBoxOk 8
      ⟨659, 675, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_85 :
    m9a4r_00_odBoxOk 8
      ⟨675, 691, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_86 :
    m9a4r_00_odBoxOk 8
      ⟨691, 707, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_87 :
    m9a4r_00_odBoxOk 8
      ⟨707, 723, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_88 :
    m9a4r_00_odBoxOk 8
      ⟨723, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_89 :
    m9a4r_00_odBoxOk 8
      ⟨739, 755, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_90 :
    m9a4r_00_odBoxOk 8
      ⟨755, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_91 :
    m9a4r_00_odBoxOk 8
      ⟨771, 787, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_92 :
    m9a4r_00_odBoxOk 8
      ⟨787, 819, 32, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_93 :
    m9a4r_00_odBoxOk 8
      ⟨819, 851, 32, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_94 :
    m9a4r_00_odBoxOk 8
      ⟨851, 883, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_95 :
    m9a4r_00_odBoxOk 8
      ⟨883, 915, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_96 :
    m9a4r_00_odBoxOk 8
      ⟨915, 947, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_97 :
    m9a4r_00_odBoxOk 8
      ⟨947, 979, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_98 :
    m9a4r_00_odBoxOk 8
      ⟨979, 1011, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_99 :
    m9a4r_00_odBoxOk 8
      ⟨1011, 1043, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_100 :
    m9a4r_00_odBoxOk 8
      ⟨1043, 1075, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_101 :
    m9a4r_00_odBoxOk 8
      ⟨1075, 1107, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_102 :
    m9a4r_00_odBoxOk 8
      ⟨1107, 1139, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_103 :
    m9a4r_00_odBoxOk 8
      ⟨1139, 1171, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_104 :
    m9a4r_00_odBoxOk 8
      ⟨1171, 1203, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_105 :
    m9a4r_00_odBoxOk 8
      ⟨1203, 1235, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_106 :
    m9a4r_00_odBoxOk 8
      ⟨1235, 1299, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_107 :
    m9a4r_00_odBoxOk 8
      ⟨1299, 1363, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_108 :
    m9a4r_00_odBoxOk 8
      ⟨1363, 1427, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_109 :
    m9a4r_00_odBoxOk 8
      ⟨2854, 2963, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_110 :
    m9a4r_00_odBoxOk 8
      ⟨2963, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 8
      48 1
      419 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 8
      48 1
      9 1 (m9a4r_00_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_59 <|
  hr
private theorem m9a4r_00_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 8
      48 1
      419 32 m9a4r_00_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od8_110 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9a4r_00_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 8
      48 1
      9 1 m9a4r_00_od8_boxes = true :=
  m9a4r_00_od8_ok_s0 <|
  m9a4r_00_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
