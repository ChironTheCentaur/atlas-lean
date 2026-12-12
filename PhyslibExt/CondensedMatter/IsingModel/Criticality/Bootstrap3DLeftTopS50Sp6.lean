/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Core

/-!
# Single Spin Chunk 6 for `[0.5120, 0.5125] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `ltS50` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS50_sp14_0 :
    ltS50_boxOk 14 ⟨480, 481, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_1 :
    ltS50_boxOk 14 ⟨481, 482, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_2 :
    ltS50_boxOk 14 ⟨482, 483, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_3 :
    ltS50_boxOk 14 ⟨483, 484, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_4 :
    ltS50_boxOk 14 ⟨484, 485, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_5 :
    ltS50_boxOk 14 ⟨485, 486, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_6 :
    ltS50_boxOk 14 ⟨486, 487, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_7 :
    ltS50_boxOk 14 ⟨487, 488, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_8 :
    ltS50_boxOk 14 ⟨488, 489, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_9 :
    ltS50_boxOk 14 ⟨489, 490, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_10 :
    ltS50_boxOk 14 ⟨490, 491, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_11 :
    ltS50_boxOk 14 ⟨491, 492, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_12 :
    ltS50_boxOk 14 ⟨246, 247, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_13 :
    ltS50_boxOk 14 ⟨247, 248, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_14 :
    ltS50_boxOk 14 ⟨248, 249, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_15 :
    ltS50_boxOk 14 ⟨249, 250, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_16 :
    ltS50_boxOk 14 ⟨250, 251, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_17 :
    ltS50_boxOk 14 ⟨251, 252, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_18 :
    ltS50_boxOk 14 ⟨252, 253, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_19 :
    ltS50_boxOk 14 ⟨253, 254, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_20 :
    ltS50_boxOk 14 ⟨254, 255, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_21 :
    ltS50_boxOk 14 ⟨255, 256, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_22 :
    ltS50_boxOk 14 ⟨256, 257, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_23 :
    ltS50_boxOk 14 ⟨257, 258, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_24 :
    ltS50_boxOk 14 ⟨258, 259, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_25 :
    ltS50_boxOk 14 ⟨259, 260, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_26 :
    ltS50_boxOk 14 ⟨260, 261, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_27 :
    ltS50_boxOk 14 ⟨261, 262, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_28 :
    ltS50_boxOk 14 ⟨131, 132, 8, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_29 :
    ltS50_boxOk 14 ⟨132, 133, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_30 :
    ltS50_boxOk 14 ⟨133, 134, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_31 :
    ltS50_boxOk 14 ⟨134, 135, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_32 :
    ltS50_boxOk 14 ⟨135, 136, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_33 :
    ltS50_boxOk 14 ⟨136, 137, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_34 :
    ltS50_boxOk 14 ⟨137, 138, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_35 :
    ltS50_boxOk 14 ⟨138, 139, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_36 :
    ltS50_boxOk 14 ⟨139, 140, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_37 :
    ltS50_boxOk 14 ⟨140, 141, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_38 :
    ltS50_boxOk 14 ⟨141, 142, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_39 :
    ltS50_boxOk 14 ⟨142, 143, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_40 :
    ltS50_boxOk 14 ⟨143, 144, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_41 :
    ltS50_boxOk 14 ⟨144, 145, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_42 :
    ltS50_boxOk 14 ⟨145, 147, 8, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_43 :
    ltS50_boxOk 14 ⟨147, 149, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_44 :
    ltS50_boxOk 14 ⟨149, 151, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_45 :
    ltS50_boxOk 14 ⟨151, 153, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_46 :
    ltS50_boxOk 14 ⟨153, 155, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_47 :
    ltS50_boxOk 14 ⟨155, 157, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_48 :
    ltS50_boxOk 14 ⟨157, 159, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_49 :
    ltS50_boxOk 14 ⟨159, 161, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_50 :
    ltS50_boxOk 14 ⟨161, 163, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_51 :
    ltS50_boxOk 14 ⟨163, 165, 8, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_52 :
    ltS50_boxOk 14 ⟨165, 167, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_53 :
    ltS50_boxOk 14 ⟨167, 169, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_54 :
    ltS50_boxOk 14 ⟨169, 171, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_55 :
    ltS50_boxOk 14 ⟨171, 175, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_56 :
    ltS50_boxOk 14 ⟨175, 179, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_57 :
    ltS50_boxOk 14 ⟨179, 183, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_58 :
    ltS50_boxOk 14 ⟨183, 187, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_59 :
    ltS50_boxOk 14 ⟨187, 191, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_60 :
    ltS50_boxOk 14 ⟨191, 195, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_61 :
    ltS50_boxOk 14 ⟨195, 199, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_62 :
    ltS50_boxOk 14 ⟨199, 203, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_63 :
    ltS50_boxOk 14 ⟨203, 207, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_64 :
    ltS50_boxOk 14 ⟨207, 211, 8, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_65 :
    ltS50_boxOk 14 ⟨211, 215, 8, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_66 :
    ltS50_boxOk 14 ⟨215, 223, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_67 :
    ltS50_boxOk 14 ⟨223, 231, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_68 :
    ltS50_boxOk 14 ⟨231, 239, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_69 :
    ltS50_boxOk 14 ⟨239, 247, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_70 :
    ltS50_boxOk 14 ⟨247, 255, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_71 :
    ltS50_boxOk 14 ⟨255, 263, 8, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_72 :
    ltS50_boxOk 14 ⟨263, 271, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_73 :
    ltS50_boxOk 14 ⟨271, 279, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_74 :
    ltS50_boxOk 14 ⟨279, 287, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_75 :
    ltS50_boxOk 14 ⟨287, 295, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_76 :
    ltS50_boxOk 14 ⟨295, 303, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_77 :
    ltS50_boxOk 14 ⟨303, 319, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_78 :
    ltS50_boxOk 14 ⟨319, 335, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_79 :
    ltS50_boxOk 14 ⟨335, 351, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_80 :
    ltS50_boxOk 14 ⟨351, 367, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_81 :
    ltS50_boxOk 14 ⟨367, 383, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_82 :
    ltS50_boxOk 14 ⟨383, 399, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_83 :
    ltS50_boxOk 14 ⟨399, 415, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_84 :
    ltS50_boxOk 14 ⟨415, 431, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_85 :
    ltS50_boxOk 14 ⟨431, 447, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_86 :
    ltS50_boxOk 14 ⟨447, 463, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_87 :
    ltS50_boxOk 14 ⟨463, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp14_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      14 60 1
      191 8 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      14 60 1
      15 1 (ltS50_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_59 <|
  hr
private theorem ltS50_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      14 60 1
      191 8 ltS50_sp14_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp14_87 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS50_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      14 60 1
      15 1 ltS50_sp14_boxes = true :=
  ltS50_sp14_ok_s0 <|
  ltS50_sp14_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
