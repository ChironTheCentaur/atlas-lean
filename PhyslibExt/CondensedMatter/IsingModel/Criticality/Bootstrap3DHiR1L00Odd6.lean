/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_od6_0 :
    hr1l_00_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_1 :
    hr1l_00_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_2 :
    hr1l_00_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_3 :
    hr1l_00_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_4 :
    hr1l_00_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_5 :
    hr1l_00_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_6 :
    hr1l_00_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_7 :
    hr1l_00_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_8 :
    hr1l_00_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_9 :
    hr1l_00_odBoxOk 6
      ⟨243, 244, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_10 :
    hr1l_00_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_11 :
    hr1l_00_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_12 :
    hr1l_00_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_13 :
    hr1l_00_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_14 :
    hr1l_00_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_15 :
    hr1l_00_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_16 :
    hr1l_00_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_17 :
    hr1l_00_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_18 :
    hr1l_00_odBoxOk 6
      ⟨248, 249, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_19 :
    hr1l_00_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_20 :
    hr1l_00_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_21 :
    hr1l_00_odBoxOk 6
      ⟨251, 252, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_22 :
    hr1l_00_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_23 :
    hr1l_00_odBoxOk 6
      ⟨253, 255, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_24 :
    hr1l_00_odBoxOk 6
      ⟨255, 257, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_25 :
    hr1l_00_odBoxOk 6
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_26 :
    hr1l_00_odBoxOk 6
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_27 :
    hr1l_00_odBoxOk 6
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_28 :
    hr1l_00_odBoxOk 6
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_29 :
    hr1l_00_odBoxOk 6
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_30 :
    hr1l_00_odBoxOk 6
      ⟨267, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_31 :
    hr1l_00_odBoxOk 6
      ⟨269, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_32 :
    hr1l_00_odBoxOk 6
      ⟨273, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_33 :
    hr1l_00_odBoxOk 6
      ⟨277, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_34 :
    hr1l_00_odBoxOk 6
      ⟨281, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_35 :
    hr1l_00_odBoxOk 6
      ⟨285, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_36 :
    hr1l_00_odBoxOk 6
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_37 :
    hr1l_00_odBoxOk 6
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_38 :
    hr1l_00_odBoxOk 6
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_39 :
    hr1l_00_odBoxOk 6
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_40 :
    hr1l_00_odBoxOk 6
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_41 :
    hr1l_00_odBoxOk 6
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_42 :
    hr1l_00_odBoxOk 6
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_43 :
    hr1l_00_odBoxOk 6
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_44 :
    hr1l_00_odBoxOk 6
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_45 :
    hr1l_00_odBoxOk 6
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_46 :
    hr1l_00_odBoxOk 6
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_47 :
    hr1l_00_odBoxOk 6
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_48 :
    hr1l_00_odBoxOk 6
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_49 :
    hr1l_00_odBoxOk 6
      ⟨341, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_50 :
    hr1l_00_odBoxOk 6
      ⟨345, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_51 :
    hr1l_00_odBoxOk 6
      ⟨349, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_52 :
    hr1l_00_odBoxOk 6
      ⟨353, 357, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_53 :
    hr1l_00_odBoxOk 6
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_54 :
    hr1l_00_odBoxOk 6
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_55 :
    hr1l_00_odBoxOk 6
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_56 :
    hr1l_00_odBoxOk 6
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_57 :
    hr1l_00_odBoxOk 6
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_58 :
    hr1l_00_odBoxOk 6
      ⟨367, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_59 :
    hr1l_00_odBoxOk 6
      ⟨369, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_60 :
    hr1l_00_odBoxOk 6
      ⟨371, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_61 :
    hr1l_00_odBoxOk 6
      ⟨373, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_62 :
    hr1l_00_odBoxOk 6
      ⟨375, 377, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_63 :
    hr1l_00_odBoxOk 6
      ⟨377, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_64 :
    hr1l_00_odBoxOk 6
      ⟨379, 381, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_65 :
    hr1l_00_odBoxOk 6
      ⟨381, 383, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_66 :
    hr1l_00_odBoxOk 6
      ⟨383, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_67 :
    hr1l_00_odBoxOk 6
      ⟨385, 387, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_68 :
    hr1l_00_odBoxOk 6
      ⟨387, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_69 :
    hr1l_00_odBoxOk 6
      ⟨389, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_70 :
    hr1l_00_odBoxOk 6
      ⟨391, 395, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_71 :
    hr1l_00_odBoxOk 6
      ⟨395, 399, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_72 :
    hr1l_00_odBoxOk 6
      ⟨399, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_73 :
    hr1l_00_odBoxOk 6
      ⟨403, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_74 :
    hr1l_00_odBoxOk 6
      ⟨407, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_75 :
    hr1l_00_odBoxOk 6
      ⟨411, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_76 :
    hr1l_00_odBoxOk 6
      ⟨415, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_77 :
    hr1l_00_odBoxOk 6
      ⟨419, 423, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_78 :
    hr1l_00_odBoxOk 6
      ⟨423, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_79 :
    hr1l_00_odBoxOk 6
      ⟨427, 435, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_80 :
    hr1l_00_odBoxOk 6
      ⟨435, 443, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_81 :
    hr1l_00_odBoxOk 6
      ⟨443, 451, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_82 :
    hr1l_00_odBoxOk 6
      ⟨451, 459, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_83 :
    hr1l_00_odBoxOk 6
      ⟨459, 467, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_84 :
    hr1l_00_odBoxOk 6
      ⟨467, 475, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_85 :
    hr1l_00_odBoxOk 6
      ⟨475, 483, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_86 :
    hr1l_00_odBoxOk 6
      ⟨483, 491, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_87 :
    hr1l_00_odBoxOk 6
      ⟨491, 507, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_88 :
    hr1l_00_odBoxOk 6
      ⟨507, 523, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_89 :
    hr1l_00_odBoxOk 6
      ⟨523, 539, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_90 :
    hr1l_00_odBoxOk 6
      ⟨539, 555, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_91 :
    hr1l_00_odBoxOk 6
      ⟨555, 571, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_92 :
    hr1l_00_odBoxOk 6
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_93 :
    hr1l_00_odBoxOk 6
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_94 :
    hr1l_00_odBoxOk 6
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_95 :
    hr1l_00_odBoxOk 6
      ⟨619, 635, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_96 :
    hr1l_00_odBoxOk 6
      ⟨635, 667, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_97 :
    hr1l_00_odBoxOk 6
      ⟨667, 699, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_98 :
    hr1l_00_odBoxOk 6
      ⟨699, 731, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_99 :
    hr1l_00_odBoxOk 6
      ⟨731, 763, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_100 :
    hr1l_00_odBoxOk 6
      ⟨763, 795, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_101 :
    hr1l_00_odBoxOk 6
      ⟨795, 827, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_102 :
    hr1l_00_odBoxOk 6
      ⟨827, 859, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_103 :
    hr1l_00_odBoxOk 6
      ⟨859, 891, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_104 :
    hr1l_00_odBoxOk 6
      ⟨891, 923, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_105 :
    hr1l_00_odBoxOk 6
      ⟨923, 987, 32, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_106 :
    hr1l_00_odBoxOk 6
      ⟨987, 1051, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_107 :
    hr1l_00_odBoxOk 6
      ⟨1051, 1115, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_108 :
    hr1l_00_odBoxOk 6
      ⟨1115, 1179, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_109 :
    hr1l_00_odBoxOk 6
      ⟨1179, 1243, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_110 :
    hr1l_00_odBoxOk 6
      ⟨1243, 1307, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_111 :
    hr1l_00_odBoxOk 6
      ⟨1307, 1371, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_112 :
    hr1l_00_odBoxOk 6
      ⟨1371, 1435, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_113 :
    hr1l_00_odBoxOk 6
      ⟨1435, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 6
      48 1
      371 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 6
      48 1
      7 1 (hr1l_00_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_59 <|
  hr
private theorem hr1l_00_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 6
      48 1
      371 32 hr1l_00_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od6_113 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem hr1l_00_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 6
      48 1
      7 1 hr1l_00_od6_boxes = true :=
  hr1l_00_od6_ok_s0 <|
  hr1l_00_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
