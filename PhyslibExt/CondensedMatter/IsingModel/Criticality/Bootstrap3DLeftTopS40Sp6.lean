/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS40Core

/-!
# Single Spin Chunk 6 for `[0.50900, 0.50975] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..16]` for `ltS40` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS40_sp14_0 :
    ltS40_boxOk 14 ⟨480, 481, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_1 :
    ltS40_boxOk 14 ⟨481, 482, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_2 :
    ltS40_boxOk 14 ⟨482, 483, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_3 :
    ltS40_boxOk 14 ⟨483, 484, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_4 :
    ltS40_boxOk 14 ⟨484, 485, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_5 :
    ltS40_boxOk 14 ⟨485, 486, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_6 :
    ltS40_boxOk 14 ⟨486, 487, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_7 :
    ltS40_boxOk 14 ⟨487, 488, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_8 :
    ltS40_boxOk 14 ⟨488, 489, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_9 :
    ltS40_boxOk 14 ⟨489, 490, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_10 :
    ltS40_boxOk 14 ⟨490, 491, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_11 :
    ltS40_boxOk 14 ⟨491, 492, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_12 :
    ltS40_boxOk 14 ⟨246, 247, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_13 :
    ltS40_boxOk 14 ⟨247, 248, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_14 :
    ltS40_boxOk 14 ⟨248, 249, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_15 :
    ltS40_boxOk 14 ⟨249, 250, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_16 :
    ltS40_boxOk 14 ⟨250, 251, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_17 :
    ltS40_boxOk 14 ⟨251, 252, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_18 :
    ltS40_boxOk 14 ⟨252, 253, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_19 :
    ltS40_boxOk 14 ⟨253, 254, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_20 :
    ltS40_boxOk 14 ⟨254, 255, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_21 :
    ltS40_boxOk 14 ⟨255, 256, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_22 :
    ltS40_boxOk 14 ⟨256, 257, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_23 :
    ltS40_boxOk 14 ⟨257, 258, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_24 :
    ltS40_boxOk 14 ⟨258, 259, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_25 :
    ltS40_boxOk 14 ⟨259, 260, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_26 :
    ltS40_boxOk 14 ⟨260, 261, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_27 :
    ltS40_boxOk 14 ⟨261, 263, 16, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_28 :
    ltS40_boxOk 14 ⟨263, 265, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_29 :
    ltS40_boxOk 14 ⟨265, 267, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_30 :
    ltS40_boxOk 14 ⟨267, 269, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_31 :
    ltS40_boxOk 14 ⟨269, 271, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_32 :
    ltS40_boxOk 14 ⟨271, 273, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_33 :
    ltS40_boxOk 14 ⟨273, 275, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_34 :
    ltS40_boxOk 14 ⟨275, 277, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_35 :
    ltS40_boxOk 14 ⟨277, 279, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_36 :
    ltS40_boxOk 14 ⟨279, 281, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_37 :
    ltS40_boxOk 14 ⟨281, 283, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_38 :
    ltS40_boxOk 14 ⟨283, 285, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_39 :
    ltS40_boxOk 14 ⟨285, 287, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_40 :
    ltS40_boxOk 14 ⟨287, 289, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_41 :
    ltS40_boxOk 14 ⟨289, 293, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_42 :
    ltS40_boxOk 14 ⟨293, 297, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_43 :
    ltS40_boxOk 14 ⟨297, 301, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_44 :
    ltS40_boxOk 14 ⟨301, 305, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_45 :
    ltS40_boxOk 14 ⟨305, 309, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_46 :
    ltS40_boxOk 14 ⟨309, 313, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_47 :
    ltS40_boxOk 14 ⟨313, 317, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_48 :
    ltS40_boxOk 14 ⟨317, 321, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_49 :
    ltS40_boxOk 14 ⟨321, 325, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_50 :
    ltS40_boxOk 14 ⟨325, 329, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_51 :
    ltS40_boxOk 14 ⟨329, 333, 16, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_52 :
    ltS40_boxOk 14 ⟨333, 337, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_53 :
    ltS40_boxOk 14 ⟨337, 341, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_54 :
    ltS40_boxOk 14 ⟨341, 349, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_55 :
    ltS40_boxOk 14 ⟨349, 357, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_56 :
    ltS40_boxOk 14 ⟨357, 365, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_57 :
    ltS40_boxOk 14 ⟨365, 373, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_58 :
    ltS40_boxOk 14 ⟨373, 381, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_59 :
    ltS40_boxOk 14 ⟨381, 389, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_60 :
    ltS40_boxOk 14 ⟨389, 397, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_61 :
    ltS40_boxOk 14 ⟨397, 405, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_62 :
    ltS40_boxOk 14 ⟨405, 413, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_63 :
    ltS40_boxOk 14 ⟨413, 421, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_64 :
    ltS40_boxOk 14 ⟨421, 429, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_65 :
    ltS40_boxOk 14 ⟨429, 445, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_66 :
    ltS40_boxOk 14 ⟨445, 461, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_67 :
    ltS40_boxOk 14 ⟨461, 477, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_68 :
    ltS40_boxOk 14 ⟨477, 493, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_69 :
    ltS40_boxOk 14 ⟨493, 509, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_70 :
    ltS40_boxOk 14 ⟨509, 525, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_71 :
    ltS40_boxOk 14 ⟨525, 541, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_72 :
    ltS40_boxOk 14 ⟨541, 557, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_73 :
    ltS40_boxOk 14 ⟨557, 573, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_74 :
    ltS40_boxOk 14 ⟨573, 589, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_75 :
    ltS40_boxOk 14 ⟨589, 605, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_76 :
    ltS40_boxOk 14 ⟨605, 637, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_77 :
    ltS40_boxOk 14 ⟨637, 669, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_78 :
    ltS40_boxOk 14 ⟨669, 701, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_79 :
    ltS40_boxOk 14 ⟨701, 733, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_80 :
    ltS40_boxOk 14 ⟨733, 765, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_81 :
    ltS40_boxOk 14 ⟨765, 797, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_82 :
    ltS40_boxOk 14 ⟨797, 829, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_83 :
    ltS40_boxOk 14 ⟨829, 861, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_84 :
    ltS40_boxOk 14 ⟨861, 893, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_85 :
    ltS40_boxOk 14 ⟨893, 925, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_86 :
    ltS40_boxOk 14 ⟨925, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp14_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      14 60 1
      389 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      14 60 1
      15 1 (ltS40_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_59 <|
  hr
private theorem ltS40_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      14 60 1
      389 16 ltS40_sp14_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp14_86 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS40_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      14 60 1
      15 1 ltS40_sp14_boxes = true :=
  ltS40_sp14_ok_s0 <|
  ltS40_sp14_ok_last

private theorem ltS40_sp16_0 :
    ltS40_boxOk 16 ⟨272, 273, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_1 :
    ltS40_boxOk 16 ⟨273, 274, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_2 :
    ltS40_boxOk 16 ⟨274, 275, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_3 :
    ltS40_boxOk 16 ⟨275, 276, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_4 :
    ltS40_boxOk 16 ⟨276, 277, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_5 :
    ltS40_boxOk 16 ⟨277, 278, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_6 :
    ltS40_boxOk 16 ⟨278, 279, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_7 :
    ltS40_boxOk 16 ⟨279, 280, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_8 :
    ltS40_boxOk 16 ⟨280, 281, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_9 :
    ltS40_boxOk 16 ⟨281, 282, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_10 :
    ltS40_boxOk 16 ⟨282, 283, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_11 :
    ltS40_boxOk 16 ⟨283, 284, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_12 :
    ltS40_boxOk 16 ⟨142, 143, 8, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_13 :
    ltS40_boxOk 16 ⟨143, 144, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_14 :
    ltS40_boxOk 16 ⟨144, 145, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_15 :
    ltS40_boxOk 16 ⟨145, 146, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_16 :
    ltS40_boxOk 16 ⟨146, 147, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_17 :
    ltS40_boxOk 16 ⟨147, 148, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_18 :
    ltS40_boxOk 16 ⟨148, 149, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_19 :
    ltS40_boxOk 16 ⟨149, 150, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_20 :
    ltS40_boxOk 16 ⟨150, 151, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_21 :
    ltS40_boxOk 16 ⟨151, 152, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_22 :
    ltS40_boxOk 16 ⟨152, 153, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_23 :
    ltS40_boxOk 16 ⟨153, 154, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_24 :
    ltS40_boxOk 16 ⟨154, 155, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_25 :
    ltS40_boxOk 16 ⟨155, 157, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_26 :
    ltS40_boxOk 16 ⟨157, 159, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_27 :
    ltS40_boxOk 16 ⟨159, 161, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_28 :
    ltS40_boxOk 16 ⟨161, 163, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_29 :
    ltS40_boxOk 16 ⟨163, 165, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_30 :
    ltS40_boxOk 16 ⟨165, 167, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_31 :
    ltS40_boxOk 16 ⟨167, 169, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_32 :
    ltS40_boxOk 16 ⟨169, 171, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_33 :
    ltS40_boxOk 16 ⟨171, 173, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_34 :
    ltS40_boxOk 16 ⟨173, 175, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_35 :
    ltS40_boxOk 16 ⟨175, 177, 8, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_36 :
    ltS40_boxOk 16 ⟨177, 179, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_37 :
    ltS40_boxOk 16 ⟨179, 183, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_38 :
    ltS40_boxOk 16 ⟨183, 187, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_39 :
    ltS40_boxOk 16 ⟨187, 191, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_40 :
    ltS40_boxOk 16 ⟨191, 195, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_41 :
    ltS40_boxOk 16 ⟨195, 199, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_42 :
    ltS40_boxOk 16 ⟨199, 203, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_43 :
    ltS40_boxOk 16 ⟨203, 207, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_44 :
    ltS40_boxOk 16 ⟨207, 211, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_45 :
    ltS40_boxOk 16 ⟨211, 215, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_46 :
    ltS40_boxOk 16 ⟨215, 219, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_47 :
    ltS40_boxOk 16 ⟨219, 223, 8, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_48 :
    ltS40_boxOk 16 ⟨223, 227, 8, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_49 :
    ltS40_boxOk 16 ⟨227, 235, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_50 :
    ltS40_boxOk 16 ⟨235, 243, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_51 :
    ltS40_boxOk 16 ⟨243, 251, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_52 :
    ltS40_boxOk 16 ⟨251, 259, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_53 :
    ltS40_boxOk 16 ⟨259, 267, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_54 :
    ltS40_boxOk 16 ⟨267, 275, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_55 :
    ltS40_boxOk 16 ⟨275, 283, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_56 :
    ltS40_boxOk 16 ⟨283, 291, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_57 :
    ltS40_boxOk 16 ⟨291, 299, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_58 :
    ltS40_boxOk 16 ⟨299, 307, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_59 :
    ltS40_boxOk 16 ⟨307, 315, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_60 :
    ltS40_boxOk 16 ⟨315, 331, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_61 :
    ltS40_boxOk 16 ⟨331, 347, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_62 :
    ltS40_boxOk 16 ⟨347, 363, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_63 :
    ltS40_boxOk 16 ⟨363, 379, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_64 :
    ltS40_boxOk 16 ⟨379, 395, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_65 :
    ltS40_boxOk 16 ⟨395, 411, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_66 :
    ltS40_boxOk 16 ⟨411, 427, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_67 :
    ltS40_boxOk 16 ⟨427, 443, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_68 :
    ltS40_boxOk 16 ⟨443, 459, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp16_69 :
    ltS40_boxOk 16 ⟨459, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS40_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      16 60 1 17 1 ltS40_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp16_69 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
