/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Odd Chunk 5 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_od5_0 :
    sms2_00_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_1 :
    sms2_00_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_2 :
    sms2_00_odBoxOk 5
      ⟨98, 99, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_3 :
    sms2_00_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_4 :
    sms2_00_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_5 :
    sms2_00_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_6 :
    sms2_00_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_7 :
    sms2_00_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_8 :
    sms2_00_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_9 :
    sms2_00_odBoxOk 5
      ⟨204, 205, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_10 :
    sms2_00_odBoxOk 5
      ⟨205, 206, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_11 :
    sms2_00_odBoxOk 5
      ⟨206, 207, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_12 :
    sms2_00_odBoxOk 5
      ⟨207, 208, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_13 :
    sms2_00_odBoxOk 5
      ⟨208, 209, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_14 :
    sms2_00_odBoxOk 5
      ⟨209, 210, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_15 :
    sms2_00_odBoxOk 5
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_16 :
    sms2_00_odBoxOk 5
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_17 :
    sms2_00_odBoxOk 5
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_18 :
    sms2_00_odBoxOk 5
      ⟨213, 214, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_19 :
    sms2_00_odBoxOk 5
      ⟨214, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_20 :
    sms2_00_odBoxOk 5
      ⟨215, 216, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_21 :
    sms2_00_odBoxOk 5
      ⟨216, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_22 :
    sms2_00_odBoxOk 5
      ⟨217, 218, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_23 :
    sms2_00_odBoxOk 5
      ⟨218, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_24 :
    sms2_00_odBoxOk 5
      ⟨219, 220, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_25 :
    sms2_00_odBoxOk 5
      ⟨440, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_26 :
    sms2_00_odBoxOk 5
      ⟨441, 442, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_27 :
    sms2_00_odBoxOk 5
      ⟨442, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_28 :
    sms2_00_odBoxOk 5
      ⟨443, 444, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_29 :
    sms2_00_odBoxOk 5
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_30 :
    sms2_00_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_31 :
    sms2_00_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_32 :
    sms2_00_odBoxOk 5
      ⟨447, 448, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_33 :
    sms2_00_odBoxOk 5
      ⟨448, 449, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_34 :
    sms2_00_odBoxOk 5
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_35 :
    sms2_00_odBoxOk 5
      ⟨450, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_36 :
    sms2_00_odBoxOk 5
      ⟨451, 452, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_37 :
    sms2_00_odBoxOk 5
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_38 :
    sms2_00_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_39 :
    sms2_00_odBoxOk 5
      ⟨227, 228, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_40 :
    sms2_00_odBoxOk 5
      ⟨228, 229, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_41 :
    sms2_00_odBoxOk 5
      ⟨229, 230, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_42 :
    sms2_00_odBoxOk 5
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_43 :
    sms2_00_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_44 :
    sms2_00_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_45 :
    sms2_00_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_46 :
    sms2_00_odBoxOk 5
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_47 :
    sms2_00_odBoxOk 5
      ⟨235, 237, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_48 :
    sms2_00_odBoxOk 5
      ⟨237, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_49 :
    sms2_00_odBoxOk 5
      ⟨239, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_50 :
    sms2_00_odBoxOk 5
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_51 :
    sms2_00_odBoxOk 5
      ⟨243, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_52 :
    sms2_00_odBoxOk 5
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_53 :
    sms2_00_odBoxOk 5
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_54 :
    sms2_00_odBoxOk 5
      ⟨249, 253, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_55 :
    sms2_00_odBoxOk 5
      ⟨253, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_56 :
    sms2_00_odBoxOk 5
      ⟨257, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_57 :
    sms2_00_odBoxOk 5
      ⟨261, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_58 :
    sms2_00_odBoxOk 5
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_59 :
    sms2_00_odBoxOk 5
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_60 :
    sms2_00_odBoxOk 5
      ⟨273, 277, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_61 :
    sms2_00_odBoxOk 5
      ⟨277, 281, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_62 :
    sms2_00_odBoxOk 5
      ⟨281, 285, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_63 :
    sms2_00_odBoxOk 5
      ⟨285, 293, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_64 :
    sms2_00_odBoxOk 5
      ⟨293, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_65 :
    sms2_00_odBoxOk 5
      ⟨301, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_66 :
    sms2_00_odBoxOk 5
      ⟨309, 317, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_67 :
    sms2_00_odBoxOk 5
      ⟨317, 325, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_68 :
    sms2_00_odBoxOk 5
      ⟨325, 333, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_69 :
    sms2_00_odBoxOk 5
      ⟨333, 341, 32, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_70 :
    sms2_00_odBoxOk 5
      ⟨341, 349, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_71 :
    sms2_00_odBoxOk 5
      ⟨349, 357, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_72 :
    sms2_00_odBoxOk 5
      ⟨357, 365, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_73 :
    sms2_00_odBoxOk 5
      ⟨365, 373, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_74 :
    sms2_00_odBoxOk 5
      ⟨373, 389, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_75 :
    sms2_00_odBoxOk 5
      ⟨389, 405, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_76 :
    sms2_00_odBoxOk 5
      ⟨405, 421, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_77 :
    sms2_00_odBoxOk 5
      ⟨421, 437, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_78 :
    sms2_00_odBoxOk 5
      ⟨437, 453, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_79 :
    sms2_00_odBoxOk 5
      ⟨453, 469, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_80 :
    sms2_00_odBoxOk 5
      ⟨469, 485, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_81 :
    sms2_00_odBoxOk 5
      ⟨485, 501, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_82 :
    sms2_00_odBoxOk 5
      ⟨501, 517, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_83 :
    sms2_00_odBoxOk 5
      ⟨517, 533, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_84 :
    sms2_00_odBoxOk 5
      ⟨533, 549, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_85 :
    sms2_00_odBoxOk 5
      ⟨549, 565, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_86 :
    sms2_00_odBoxOk 5
      ⟨565, 581, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_87 :
    sms2_00_odBoxOk 5
      ⟨581, 597, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_88 :
    sms2_00_odBoxOk 5
      ⟨597, 629, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_89 :
    sms2_00_odBoxOk 5
      ⟨629, 661, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_90 :
    sms2_00_odBoxOk 5
      ⟨661, 693, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_91 :
    sms2_00_odBoxOk 5
      ⟨693, 725, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_92 :
    sms2_00_odBoxOk 5
      ⟨725, 757, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_93 :
    sms2_00_odBoxOk 5
      ⟨757, 789, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_94 :
    sms2_00_odBoxOk 5
      ⟨789, 821, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_95 :
    sms2_00_odBoxOk 5
      ⟨821, 853, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_96 :
    sms2_00_odBoxOk 5
      ⟨853, 885, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_97 :
    sms2_00_odBoxOk 5
      ⟨885, 917, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_98 :
    sms2_00_odBoxOk 5
      ⟨917, 949, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_99 :
    sms2_00_odBoxOk 5
      ⟨949, 981, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_100 :
    sms2_00_odBoxOk 5
      ⟨981, 1013, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_101 :
    sms2_00_odBoxOk 5
      ⟨1013, 1077, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_102 :
    sms2_00_odBoxOk 5
      ⟨1077, 1141, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_103 :
    sms2_00_odBoxOk 5
      ⟨1141, 1205, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_104 :
    sms2_00_odBoxOk 5
      ⟨1205, 1269, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_105 :
    sms2_00_odBoxOk 5
      ⟨1269, 1333, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_106 :
    sms2_00_odBoxOk 5
      ⟨1333, 1397, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_107 :
    sms2_00_odBoxOk 5
      ⟨1397, 1461, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_108 :
    sms2_00_odBoxOk 5
      ⟨1461, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 5
      48 1
      273 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 5
      48 1
      6 1 (sms2_00_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_59 <|
  hr
private theorem sms2_00_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 5
      48 1
      273 32 sms2_00_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od5_108 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms2_00_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 5
      48 1
      6 1 sms2_00_od5_boxes = true :=
  sms2_00_od5_ok_s0 <|
  sms2_00_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
