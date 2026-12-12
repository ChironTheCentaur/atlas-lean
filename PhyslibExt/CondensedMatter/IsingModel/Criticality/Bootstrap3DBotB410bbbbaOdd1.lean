/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaCore

/-!
# Mixed Odd Chunk 1 for `[0.51805,0.5184]x[1.37375,1.374375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b4_10bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbba_od1_0 :
    b4_10bbbba_odBoxOk 1
      ⟨128, 129, 64, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_1 :
    b4_10bbbba_odBoxOk 1
      ⟨129, 131, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_2 :
    b4_10bbbba_odBoxOk 1
      ⟨131, 135, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_3 :
    b4_10bbbba_odBoxOk 1
      ⟨135, 143, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_4 :
    b4_10bbbba_odBoxOk 1
      ⟨143, 151, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_5 :
    b4_10bbbba_odBoxOk 1
      ⟨151, 159, 64, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_6 :
    b4_10bbbba_odBoxOk 1
      ⟨159, 167, 64, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_7 :
    b4_10bbbba_odBoxOk 1
      ⟨167, 175, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_8 :
    b4_10bbbba_odBoxOk 1
      ⟨175, 183, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_9 :
    b4_10bbbba_odBoxOk 1
      ⟨183, 191, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_10 :
    b4_10bbbba_odBoxOk 1
      ⟨191, 199, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_11 :
    b4_10bbbba_odBoxOk 1
      ⟨199, 207, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_12 :
    b4_10bbbba_odBoxOk 1
      ⟨207, 215, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_13 :
    b4_10bbbba_odBoxOk 1
      ⟨215, 223, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_14 :
    b4_10bbbba_odBoxOk 1
      ⟨223, 231, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_15 :
    b4_10bbbba_odBoxOk 1
      ⟨231, 239, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_16 :
    b4_10bbbba_odBoxOk 1
      ⟨239, 247, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_17 :
    b4_10bbbba_odBoxOk 1
      ⟨247, 255, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_18 :
    b4_10bbbba_odBoxOk 1
      ⟨255, 263, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_19 :
    b4_10bbbba_odBoxOk 1
      ⟨263, 271, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_20 :
    b4_10bbbba_odBoxOk 1
      ⟨271, 279, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_21 :
    b4_10bbbba_odBoxOk 1
      ⟨279, 287, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_22 :
    b4_10bbbba_odBoxOk 1
      ⟨287, 295, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_23 :
    b4_10bbbba_odBoxOk 1
      ⟨295, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_24 :
    b4_10bbbba_odBoxOk 1
      ⟨303, 307, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_25 :
    b4_10bbbba_odBoxOk 1
      ⟨307, 311, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_26 :
    b4_10bbbba_odBoxOk 1
      ⟨311, 315, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_27 :
    b4_10bbbba_odBoxOk 1
      ⟨315, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_28 :
    b4_10bbbba_odBoxOk 1
      ⟨319, 323, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_29 :
    b4_10bbbba_odBoxOk 1
      ⟨323, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_30 :
    b4_10bbbba_odBoxOk 1
      ⟨327, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_31 :
    b4_10bbbba_odBoxOk 1
      ⟨331, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_32 :
    b4_10bbbba_odBoxOk 1
      ⟨335, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_33 :
    b4_10bbbba_odBoxOk 1
      ⟨339, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_34 :
    b4_10bbbba_odBoxOk 1
      ⟨343, 347, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_35 :
    b4_10bbbba_odBoxOk 1
      ⟨347, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_36 :
    b4_10bbbba_odBoxOk 1
      ⟨355, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_37 :
    b4_10bbbba_odBoxOk 1
      ⟨363, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_38 :
    b4_10bbbba_odBoxOk 1
      ⟨371, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_39 :
    b4_10bbbba_odBoxOk 1
      ⟨379, 387, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_40 :
    b4_10bbbba_odBoxOk 1
      ⟨387, 395, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_41 :
    b4_10bbbba_odBoxOk 1
      ⟨395, 403, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_42 :
    b4_10bbbba_odBoxOk 1
      ⟨403, 411, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_43 :
    b4_10bbbba_odBoxOk 1
      ⟨411, 419, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_44 :
    b4_10bbbba_odBoxOk 1
      ⟨419, 427, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_45 :
    b4_10bbbba_odBoxOk 1
      ⟨427, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_46 :
    b4_10bbbba_odBoxOk 1
      ⟨443, 459, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_47 :
    b4_10bbbba_odBoxOk 1
      ⟨459, 475, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_48 :
    b4_10bbbba_odBoxOk 1
      ⟨475, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_49 :
    b4_10bbbba_odBoxOk 1
      ⟨491, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_50 :
    b4_10bbbba_odBoxOk 1
      ⟨507, 523, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_51 :
    b4_10bbbba_odBoxOk 1
      ⟨523, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_52 :
    b4_10bbbba_odBoxOk 1
      ⟨539, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_53 :
    b4_10bbbba_odBoxOk 1
      ⟨555, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_54 :
    b4_10bbbba_odBoxOk 1
      ⟨571, 587, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_55 :
    b4_10bbbba_odBoxOk 1
      ⟨587, 603, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_56 :
    b4_10bbbba_odBoxOk 1
      ⟨603, 619, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_57 :
    b4_10bbbba_odBoxOk 1
      ⟨619, 635, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_58 :
    b4_10bbbba_odBoxOk 1
      ⟨635, 651, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_59 :
    b4_10bbbba_odBoxOk 1
      ⟨651, 667, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_60 :
    b4_10bbbba_odBoxOk 1
      ⟨667, 683, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_61 :
    b4_10bbbba_odBoxOk 1
      ⟨683, 699, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_62 :
    b4_10bbbba_odBoxOk 1
      ⟨699, 715, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_63 :
    b4_10bbbba_odBoxOk 1
      ⟨715, 731, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_64 :
    b4_10bbbba_odBoxOk 1
      ⟨731, 747, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_65 :
    b4_10bbbba_odBoxOk 1
      ⟨747, 763, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_66 :
    b4_10bbbba_odBoxOk 1
      ⟨763, 779, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_67 :
    b4_10bbbba_odBoxOk 1
      ⟨779, 795, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_68 :
    b4_10bbbba_odBoxOk 1
      ⟨795, 827, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_69 :
    b4_10bbbba_odBoxOk 1
      ⟨827, 859, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_70 :
    b4_10bbbba_odBoxOk 1
      ⟨859, 891, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_71 :
    b4_10bbbba_odBoxOk 1
      ⟨891, 923, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_72 :
    b4_10bbbba_odBoxOk 1
      ⟨923, 955, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_73 :
    b4_10bbbba_odBoxOk 1
      ⟨955, 987, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_74 :
    b4_10bbbba_odBoxOk 1
      ⟨987, 1019, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_75 :
    b4_10bbbba_odBoxOk 1
      ⟨1019, 1051, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_76 :
    b4_10bbbba_odBoxOk 1
      ⟨1051, 1083, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_77 :
    b4_10bbbba_odBoxOk 1
      ⟨1083, 1115, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_78 :
    b4_10bbbba_odBoxOk 1
      ⟨1115, 1147, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_79 :
    b4_10bbbba_odBoxOk 1
      ⟨1147, 1211, 64, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_80 :
    b4_10bbbba_odBoxOk 1
      ⟨1211, 1275, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_81 :
    b4_10bbbba_odBoxOk 1
      ⟨1275, 1339, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_82 :
    b4_10bbbba_odBoxOk 1
      ⟨1339, 1403, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_83 :
    b4_10bbbba_odBoxOk 1
      ⟨1403, 1467, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_84 :
    b4_10bbbba_odBoxOk 1
      ⟨1467, 1531, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_85 :
    b4_10bbbba_odBoxOk 1
      ⟨1531, 1595, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_86 :
    b4_10bbbba_odBoxOk 1
      ⟨1595, 1659, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_87 :
    b4_10bbbba_odBoxOk 1
      ⟨1659, 1723, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_88 :
    b4_10bbbba_odBoxOk 1
      ⟨1723, 1787, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_89 :
    b4_10bbbba_odBoxOk 1
      ⟨1787, 1915, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_90 :
    b4_10bbbba_odBoxOk 1
      ⟨1915, 2043, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_91 :
    b4_10bbbba_odBoxOk 1
      ⟨2043, 2171, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_92 :
    b4_10bbbba_odBoxOk 1
      ⟨2171, 2299, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_93 :
    b4_10bbbba_odBoxOk 1
      ⟨2299, 2427, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_94 :
    b4_10bbbba_odBoxOk 1
      ⟨2427, 2555, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_95 :
    b4_10bbbba_odBoxOk 1
      ⟨2555, 2683, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_96 :
    b4_10bbbba_odBoxOk 1
      ⟨2683, 2811, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_97 :
    b4_10bbbba_odBoxOk 1
      ⟨2811, 2939, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_98 :
    b4_10bbbba_odBoxOk 1
      ⟨2939, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 1
      48 1
      667 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 1
      48 1
      2 1 (b4_10bbbba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_59 <|
  hr
private theorem b4_10bbbba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 1
      48 1
      667 64 b4_10bbbba_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_od1_98 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10bbbba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_pPos b4_10bbbba_pNeg b4_10bbbba_pPosCol b4_10bbbba_pNegCol
      20722 20736 54950 54975 40000 1
      48 1
      2 1 b4_10bbbba_od1_boxes = true :=
  b4_10bbbba_od1_ok_s0 <|
  b4_10bbbba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
