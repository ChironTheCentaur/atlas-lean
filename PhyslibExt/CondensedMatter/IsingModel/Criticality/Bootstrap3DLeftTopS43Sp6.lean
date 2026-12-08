/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS43Core

/-!
# Single Spin Chunk 6 for `[0.51125, 0.51185] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..16]` for `ltS43` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS43_sp14_0 :
    ltS43_boxOk 14 ⟨480, 481, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_1 :
    ltS43_boxOk 14 ⟨481, 482, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_2 :
    ltS43_boxOk 14 ⟨482, 483, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_3 :
    ltS43_boxOk 14 ⟨483, 484, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_4 :
    ltS43_boxOk 14 ⟨484, 485, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_5 :
    ltS43_boxOk 14 ⟨485, 486, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_6 :
    ltS43_boxOk 14 ⟨486, 487, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_7 :
    ltS43_boxOk 14 ⟨487, 488, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_8 :
    ltS43_boxOk 14 ⟨488, 489, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_9 :
    ltS43_boxOk 14 ⟨489, 490, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_10 :
    ltS43_boxOk 14 ⟨490, 491, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_11 :
    ltS43_boxOk 14 ⟨491, 492, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_12 :
    ltS43_boxOk 14 ⟨492, 493, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_13 :
    ltS43_boxOk 14 ⟨493, 495, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_14 :
    ltS43_boxOk 14 ⟨495, 497, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_15 :
    ltS43_boxOk 14 ⟨497, 499, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_16 :
    ltS43_boxOk 14 ⟨499, 501, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_17 :
    ltS43_boxOk 14 ⟨501, 503, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_18 :
    ltS43_boxOk 14 ⟨503, 505, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_19 :
    ltS43_boxOk 14 ⟨505, 507, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_20 :
    ltS43_boxOk 14 ⟨507, 509, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_21 :
    ltS43_boxOk 14 ⟨509, 511, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_22 :
    ltS43_boxOk 14 ⟨511, 513, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_23 :
    ltS43_boxOk 14 ⟨513, 515, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_24 :
    ltS43_boxOk 14 ⟨515, 517, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_25 :
    ltS43_boxOk 14 ⟨517, 519, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_26 :
    ltS43_boxOk 14 ⟨519, 521, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_27 :
    ltS43_boxOk 14 ⟨521, 523, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_28 :
    ltS43_boxOk 14 ⟨523, 527, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_29 :
    ltS43_boxOk 14 ⟨527, 531, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_30 :
    ltS43_boxOk 14 ⟨531, 535, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_31 :
    ltS43_boxOk 14 ⟨535, 539, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_32 :
    ltS43_boxOk 14 ⟨539, 543, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_33 :
    ltS43_boxOk 14 ⟨543, 547, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_34 :
    ltS43_boxOk 14 ⟨547, 551, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_35 :
    ltS43_boxOk 14 ⟨551, 555, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_36 :
    ltS43_boxOk 14 ⟨555, 559, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_37 :
    ltS43_boxOk 14 ⟨559, 563, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_38 :
    ltS43_boxOk 14 ⟨563, 567, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_39 :
    ltS43_boxOk 14 ⟨567, 571, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_40 :
    ltS43_boxOk 14 ⟨571, 575, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_41 :
    ltS43_boxOk 14 ⟨575, 579, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_42 :
    ltS43_boxOk 14 ⟨579, 587, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_43 :
    ltS43_boxOk 14 ⟨587, 595, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_44 :
    ltS43_boxOk 14 ⟨595, 603, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_45 :
    ltS43_boxOk 14 ⟨603, 611, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_46 :
    ltS43_boxOk 14 ⟨611, 619, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_47 :
    ltS43_boxOk 14 ⟨619, 627, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_48 :
    ltS43_boxOk 14 ⟨627, 635, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_49 :
    ltS43_boxOk 14 ⟨635, 643, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_50 :
    ltS43_boxOk 14 ⟨643, 651, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_51 :
    ltS43_boxOk 14 ⟨651, 659, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_52 :
    ltS43_boxOk 14 ⟨659, 667, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_53 :
    ltS43_boxOk 14 ⟨667, 675, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_54 :
    ltS43_boxOk 14 ⟨675, 683, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_55 :
    ltS43_boxOk 14 ⟨683, 699, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_56 :
    ltS43_boxOk 14 ⟨699, 715, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_57 :
    ltS43_boxOk 14 ⟨715, 731, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_58 :
    ltS43_boxOk 14 ⟨731, 747, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_59 :
    ltS43_boxOk 14 ⟨747, 763, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_60 :
    ltS43_boxOk 14 ⟨763, 779, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_61 :
    ltS43_boxOk 14 ⟨779, 795, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_62 :
    ltS43_boxOk 14 ⟨795, 811, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_63 :
    ltS43_boxOk 14 ⟨811, 827, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_64 :
    ltS43_boxOk 14 ⟨827, 843, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_65 :
    ltS43_boxOk 14 ⟨843, 859, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_66 :
    ltS43_boxOk 14 ⟨859, 891, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_67 :
    ltS43_boxOk 14 ⟨891, 923, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_68 :
    ltS43_boxOk 14 ⟨923, 955, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_69 :
    ltS43_boxOk 14 ⟨955, 987, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_70 :
    ltS43_boxOk 14 ⟨987, 1019, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_71 :
    ltS43_boxOk 14 ⟨1019, 1051, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_72 :
    ltS43_boxOk 14 ⟨1051, 1083, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_73 :
    ltS43_boxOk 14 ⟨1083, 1115, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_74 :
    ltS43_boxOk 14 ⟨1115, 1147, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_75 :
    ltS43_boxOk 14 ⟨1147, 1179, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_76 :
    ltS43_boxOk 14 ⟨1179, 1211, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_77 :
    ltS43_boxOk 14 ⟨1211, 1275, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_78 :
    ltS43_boxOk 14 ⟨1275, 1339, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_79 :
    ltS43_boxOk 14 ⟨1339, 1403, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_80 :
    ltS43_boxOk 14 ⟨1403, 1467, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_81 :
    ltS43_boxOk 14 ⟨1467, 1531, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_82 :
    ltS43_boxOk 14 ⟨1531, 1595, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_83 :
    ltS43_boxOk 14 ⟨1595, 1659, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_84 :
    ltS43_boxOk 14 ⟨1659, 1723, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_85 :
    ltS43_boxOk 14 ⟨1723, 1787, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_86 :
    ltS43_boxOk 14 ⟨1787, 1851, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_87 :
    ltS43_boxOk 14 ⟨1851, 1920, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp14_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      14 60 1
      763 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      14 60 1
      15 1 (ltS43_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_59 <|
  hr
private theorem ltS43_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      14 60 1
      763 32 ltS43_sp14_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp14_87 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS43_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      14 60 1
      15 1 ltS43_sp14_boxes = true :=
  ltS43_sp14_ok_s0 <|
  ltS43_sp14_ok_last

private theorem ltS43_sp16_0 :
    ltS43_boxOk 16 ⟨272, 273, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_1 :
    ltS43_boxOk 16 ⟨273, 274, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_2 :
    ltS43_boxOk 16 ⟨274, 275, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_3 :
    ltS43_boxOk 16 ⟨275, 276, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_4 :
    ltS43_boxOk 16 ⟨276, 277, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_5 :
    ltS43_boxOk 16 ⟨277, 278, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_6 :
    ltS43_boxOk 16 ⟨278, 279, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_7 :
    ltS43_boxOk 16 ⟨279, 280, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_8 :
    ltS43_boxOk 16 ⟨280, 281, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_9 :
    ltS43_boxOk 16 ⟨281, 282, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_10 :
    ltS43_boxOk 16 ⟨282, 283, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_11 :
    ltS43_boxOk 16 ⟨283, 284, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_12 :
    ltS43_boxOk 16 ⟨142, 143, 8, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_13 :
    ltS43_boxOk 16 ⟨143, 144, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_14 :
    ltS43_boxOk 16 ⟨144, 145, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_15 :
    ltS43_boxOk 16 ⟨145, 146, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_16 :
    ltS43_boxOk 16 ⟨146, 147, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_17 :
    ltS43_boxOk 16 ⟨147, 148, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_18 :
    ltS43_boxOk 16 ⟨148, 149, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_19 :
    ltS43_boxOk 16 ⟨149, 150, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_20 :
    ltS43_boxOk 16 ⟨150, 151, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_21 :
    ltS43_boxOk 16 ⟨151, 152, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_22 :
    ltS43_boxOk 16 ⟨152, 153, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_23 :
    ltS43_boxOk 16 ⟨153, 154, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_24 :
    ltS43_boxOk 16 ⟨154, 155, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_25 :
    ltS43_boxOk 16 ⟨155, 157, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_26 :
    ltS43_boxOk 16 ⟨157, 159, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_27 :
    ltS43_boxOk 16 ⟨159, 161, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_28 :
    ltS43_boxOk 16 ⟨161, 163, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_29 :
    ltS43_boxOk 16 ⟨163, 165, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_30 :
    ltS43_boxOk 16 ⟨165, 167, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_31 :
    ltS43_boxOk 16 ⟨167, 169, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_32 :
    ltS43_boxOk 16 ⟨169, 171, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_33 :
    ltS43_boxOk 16 ⟨171, 173, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_34 :
    ltS43_boxOk 16 ⟨173, 175, 8, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_35 :
    ltS43_boxOk 16 ⟨175, 177, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_36 :
    ltS43_boxOk 16 ⟨177, 179, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_37 :
    ltS43_boxOk 16 ⟨179, 181, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_38 :
    ltS43_boxOk 16 ⟨181, 185, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_39 :
    ltS43_boxOk 16 ⟨185, 189, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_40 :
    ltS43_boxOk 16 ⟨189, 193, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_41 :
    ltS43_boxOk 16 ⟨193, 197, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_42 :
    ltS43_boxOk 16 ⟨197, 201, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_43 :
    ltS43_boxOk 16 ⟨201, 205, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_44 :
    ltS43_boxOk 16 ⟨205, 209, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_45 :
    ltS43_boxOk 16 ⟨209, 213, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_46 :
    ltS43_boxOk 16 ⟨213, 217, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_47 :
    ltS43_boxOk 16 ⟨217, 221, 8, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_48 :
    ltS43_boxOk 16 ⟨221, 225, 8, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_49 :
    ltS43_boxOk 16 ⟨225, 233, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_50 :
    ltS43_boxOk 16 ⟨233, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_51 :
    ltS43_boxOk 16 ⟨241, 249, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_52 :
    ltS43_boxOk 16 ⟨249, 257, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_53 :
    ltS43_boxOk 16 ⟨257, 265, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_54 :
    ltS43_boxOk 16 ⟨265, 273, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_55 :
    ltS43_boxOk 16 ⟨273, 281, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_56 :
    ltS43_boxOk 16 ⟨281, 289, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_57 :
    ltS43_boxOk 16 ⟨289, 297, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_58 :
    ltS43_boxOk 16 ⟨297, 305, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_59 :
    ltS43_boxOk 16 ⟨305, 313, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_60 :
    ltS43_boxOk 16 ⟨313, 329, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_61 :
    ltS43_boxOk 16 ⟨329, 345, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_62 :
    ltS43_boxOk 16 ⟨345, 361, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_63 :
    ltS43_boxOk 16 ⟨361, 377, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_64 :
    ltS43_boxOk 16 ⟨377, 393, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_65 :
    ltS43_boxOk 16 ⟨393, 409, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_66 :
    ltS43_boxOk 16 ⟨409, 425, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_67 :
    ltS43_boxOk 16 ⟨425, 441, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_68 :
    ltS43_boxOk 16 ⟨441, 457, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp16_69 :
    ltS43_boxOk 16 ⟨457, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS43_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      16 60 1 17 1 ltS43_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp16_69 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
