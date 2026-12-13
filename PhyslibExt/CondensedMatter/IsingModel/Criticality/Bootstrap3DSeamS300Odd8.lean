/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Odd Chunk 8 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_od8_0 :
    sms3_00_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_1 :
    sms3_00_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_2 :
    sms3_00_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_3 :
    sms3_00_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_4 :
    sms3_00_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_5 :
    sms3_00_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_6 :
    sms3_00_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_7 :
    sms3_00_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_8 :
    sms3_00_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_9 :
    sms3_00_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_10 :
    sms3_00_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_11 :
    sms3_00_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_12 :
    sms3_00_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_13 :
    sms3_00_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_14 :
    sms3_00_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_15 :
    sms3_00_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_16 :
    sms3_00_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_17 :
    sms3_00_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_18 :
    sms3_00_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_19 :
    sms3_00_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_20 :
    sms3_00_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_21 :
    sms3_00_odBoxOk 8
      ⟨649, 650, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_22 :
    sms3_00_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_23 :
    sms3_00_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_24 :
    sms3_00_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_25 :
    sms3_00_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_26 :
    sms3_00_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_27 :
    sms3_00_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_28 :
    sms3_00_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_29 :
    sms3_00_odBoxOk 8
      ⟨657, 658, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_30 :
    sms3_00_odBoxOk 8
      ⟨329, 330, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_31 :
    sms3_00_odBoxOk 8
      ⟨330, 331, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_32 :
    sms3_00_odBoxOk 8
      ⟨331, 332, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_33 :
    sms3_00_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_34 :
    sms3_00_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_35 :
    sms3_00_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_36 :
    sms3_00_odBoxOk 8
      ⟨335, 336, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_37 :
    sms3_00_odBoxOk 8
      ⟨336, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_38 :
    sms3_00_odBoxOk 8
      ⟨337, 339, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_39 :
    sms3_00_odBoxOk 8
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_40 :
    sms3_00_odBoxOk 8
      ⟨341, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_41 :
    sms3_00_odBoxOk 8
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_42 :
    sms3_00_odBoxOk 8
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_43 :
    sms3_00_odBoxOk 8
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_44 :
    sms3_00_odBoxOk 8
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_45 :
    sms3_00_odBoxOk 8
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_46 :
    sms3_00_odBoxOk 8
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_47 :
    sms3_00_odBoxOk 8
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_48 :
    sms3_00_odBoxOk 8
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_49 :
    sms3_00_odBoxOk 8
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_50 :
    sms3_00_odBoxOk 8
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_51 :
    sms3_00_odBoxOk 8
      ⟨363, 367, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_52 :
    sms3_00_odBoxOk 8
      ⟨367, 371, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_53 :
    sms3_00_odBoxOk 8
      ⟨371, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_54 :
    sms3_00_odBoxOk 8
      ⟨375, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_55 :
    sms3_00_odBoxOk 8
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_56 :
    sms3_00_odBoxOk 8
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_57 :
    sms3_00_odBoxOk 8
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_58 :
    sms3_00_odBoxOk 8
      ⟨391, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_59 :
    sms3_00_odBoxOk 8
      ⟨395, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_60 :
    sms3_00_odBoxOk 8
      ⟨399, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_61 :
    sms3_00_odBoxOk 8
      ⟨403, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_62 :
    sms3_00_odBoxOk 8
      ⟨407, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_63 :
    sms3_00_odBoxOk 8
      ⟨411, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_64 :
    sms3_00_odBoxOk 8
      ⟨415, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_65 :
    sms3_00_odBoxOk 8
      ⟨419, 423, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_66 :
    sms3_00_odBoxOk 8
      ⟨423, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_67 :
    sms3_00_odBoxOk 8
      ⟨427, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_68 :
    sms3_00_odBoxOk 8
      ⟨431, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_69 :
    sms3_00_odBoxOk 8
      ⟨435, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_70 :
    sms3_00_odBoxOk 8
      ⟨439, 443, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_71 :
    sms3_00_odBoxOk 8
      ⟨443, 451, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_72 :
    sms3_00_odBoxOk 8
      ⟨451, 459, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_73 :
    sms3_00_odBoxOk 8
      ⟨459, 467, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_74 :
    sms3_00_odBoxOk 8
      ⟨467, 475, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_75 :
    sms3_00_odBoxOk 8
      ⟨475, 483, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_76 :
    sms3_00_odBoxOk 8
      ⟨483, 491, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_77 :
    sms3_00_odBoxOk 8
      ⟨491, 499, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_78 :
    sms3_00_odBoxOk 8
      ⟨499, 507, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_79 :
    sms3_00_odBoxOk 8
      ⟨507, 515, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_80 :
    sms3_00_odBoxOk 8
      ⟨515, 523, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_81 :
    sms3_00_odBoxOk 8
      ⟨523, 531, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_82 :
    sms3_00_odBoxOk 8
      ⟨531, 539, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_83 :
    sms3_00_odBoxOk 8
      ⟨539, 547, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_84 :
    sms3_00_odBoxOk 8
      ⟨547, 555, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_85 :
    sms3_00_odBoxOk 8
      ⟨555, 571, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_86 :
    sms3_00_odBoxOk 8
      ⟨571, 587, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_87 :
    sms3_00_odBoxOk 8
      ⟨587, 603, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_88 :
    sms3_00_odBoxOk 8
      ⟨603, 619, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_89 :
    sms3_00_odBoxOk 8
      ⟨619, 635, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_90 :
    sms3_00_odBoxOk 8
      ⟨635, 651, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_91 :
    sms3_00_odBoxOk 8
      ⟨651, 667, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_92 :
    sms3_00_odBoxOk 8
      ⟨667, 683, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_93 :
    sms3_00_odBoxOk 8
      ⟨683, 699, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_94 :
    sms3_00_odBoxOk 8
      ⟨699, 715, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_95 :
    sms3_00_odBoxOk 8
      ⟨715, 731, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_96 :
    sms3_00_odBoxOk 8
      ⟨731, 747, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_97 :
    sms3_00_odBoxOk 8
      ⟨747, 763, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_98 :
    sms3_00_odBoxOk 8
      ⟨763, 795, 32, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_99 :
    sms3_00_odBoxOk 8
      ⟨795, 827, 32, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_100 :
    sms3_00_odBoxOk 8
      ⟨827, 859, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_101 :
    sms3_00_odBoxOk 8
      ⟨859, 891, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_102 :
    sms3_00_odBoxOk 8
      ⟨891, 923, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_103 :
    sms3_00_odBoxOk 8
      ⟨923, 955, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_104 :
    sms3_00_odBoxOk 8
      ⟨955, 987, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_105 :
    sms3_00_odBoxOk 8
      ⟨987, 1019, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_106 :
    sms3_00_odBoxOk 8
      ⟨1019, 1051, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_107 :
    sms3_00_odBoxOk 8
      ⟨1051, 1083, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_108 :
    sms3_00_odBoxOk 8
      ⟨1083, 1115, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_109 :
    sms3_00_odBoxOk 8
      ⟨1115, 1147, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_110 :
    sms3_00_odBoxOk 8
      ⟨1147, 1179, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_111 :
    sms3_00_odBoxOk 8
      ⟨1179, 1211, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_112 :
    sms3_00_odBoxOk 8
      ⟨1211, 1275, 32, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_113 :
    sms3_00_odBoxOk 8
      ⟨1275, 1339, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_114 :
    sms3_00_odBoxOk 8
      ⟨1339, 1403, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_115 :
    sms3_00_odBoxOk 8
      ⟨1403, 1467, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_116 :
    sms3_00_odBoxOk 8
      ⟨1467, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 8
      48 1
      399 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 8
      48 1
      9 1 (sms3_00_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_59 <|
  hr
private theorem sms3_00_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 8
      48 1
      399 32 sms3_00_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od8_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms3_00_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 8
      48 1
      9 1 sms3_00_od8_boxes = true :=
  sms3_00_od8_ok_s0 <|
  sms3_00_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
