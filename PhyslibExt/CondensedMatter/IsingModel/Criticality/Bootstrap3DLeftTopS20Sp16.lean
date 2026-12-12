/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 16 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [34..34]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp34_0 :
    ltS20_boxOk 34 ⟨1120, 1121, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_1 :
    ltS20_boxOk 34 ⟨1121, 1122, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_2 :
    ltS20_boxOk 34 ⟨561, 562, 16, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_3 :
    ltS20_boxOk 34 ⟨562, 563, 16, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_4 :
    ltS20_boxOk 34 ⟨563, 564, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_5 :
    ltS20_boxOk 34 ⟨564, 565, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_6 :
    ltS20_boxOk 34 ⟨565, 566, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_7 :
    ltS20_boxOk 34 ⟨566, 567, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_8 :
    ltS20_boxOk 34 ⟨567, 568, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_9 :
    ltS20_boxOk 34 ⟨568, 569, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_10 :
    ltS20_boxOk 34 ⟨569, 570, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_11 :
    ltS20_boxOk 34 ⟨570, 571, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_12 :
    ltS20_boxOk 34 ⟨571, 572, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_13 :
    ltS20_boxOk 34 ⟨572, 573, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_14 :
    ltS20_boxOk 34 ⟨573, 574, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_15 :
    ltS20_boxOk 34 ⟨574, 575, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_16 :
    ltS20_boxOk 34 ⟨575, 576, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_17 :
    ltS20_boxOk 34 ⟨576, 577, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_18 :
    ltS20_boxOk 34 ⟨577, 578, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_19 :
    ltS20_boxOk 34 ⟨578, 579, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_20 :
    ltS20_boxOk 34 ⟨579, 580, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_21 :
    ltS20_boxOk 34 ⟨580, 581, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_22 :
    ltS20_boxOk 34 ⟨581, 582, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_23 :
    ltS20_boxOk 34 ⟨291, 292, 8, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_24 :
    ltS20_boxOk 34 ⟨292, 293, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_25 :
    ltS20_boxOk 34 ⟨293, 294, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_26 :
    ltS20_boxOk 34 ⟨294, 295, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_27 :
    ltS20_boxOk 34 ⟨295, 296, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_28 :
    ltS20_boxOk 34 ⟨296, 297, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_29 :
    ltS20_boxOk 34 ⟨297, 298, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_30 :
    ltS20_boxOk 34 ⟨298, 299, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_31 :
    ltS20_boxOk 34 ⟨299, 300, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_32 :
    ltS20_boxOk 34 ⟨300, 301, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_33 :
    ltS20_boxOk 34 ⟨301, 302, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_34 :
    ltS20_boxOk 34 ⟨302, 303, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_35 :
    ltS20_boxOk 34 ⟨303, 304, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_36 :
    ltS20_boxOk 34 ⟨304, 305, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_37 :
    ltS20_boxOk 34 ⟨305, 306, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_38 :
    ltS20_boxOk 34 ⟨306, 307, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_39 :
    ltS20_boxOk 34 ⟨307, 308, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_40 :
    ltS20_boxOk 34 ⟨308, 309, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_41 :
    ltS20_boxOk 34 ⟨309, 310, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_42 :
    ltS20_boxOk 34 ⟨310, 311, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_43 :
    ltS20_boxOk 34 ⟨311, 312, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_44 :
    ltS20_boxOk 34 ⟨312, 313, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_45 :
    ltS20_boxOk 34 ⟨313, 314, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_46 :
    ltS20_boxOk 34 ⟨314, 315, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_47 :
    ltS20_boxOk 34 ⟨315, 316, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_48 :
    ltS20_boxOk 34 ⟨316, 317, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_49 :
    ltS20_boxOk 34 ⟨317, 319, 8, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_50 :
    ltS20_boxOk 34 ⟨319, 321, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_51 :
    ltS20_boxOk 34 ⟨321, 323, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_52 :
    ltS20_boxOk 34 ⟨323, 325, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_53 :
    ltS20_boxOk 34 ⟨325, 327, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_54 :
    ltS20_boxOk 34 ⟨327, 329, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_55 :
    ltS20_boxOk 34 ⟨329, 331, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_56 :
    ltS20_boxOk 34 ⟨331, 333, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_57 :
    ltS20_boxOk 34 ⟨333, 335, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_58 :
    ltS20_boxOk 34 ⟨335, 337, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_59 :
    ltS20_boxOk 34 ⟨337, 339, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_60 :
    ltS20_boxOk 34 ⟨339, 341, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_61 :
    ltS20_boxOk 34 ⟨341, 343, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_62 :
    ltS20_boxOk 34 ⟨343, 345, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_63 :
    ltS20_boxOk 34 ⟨345, 347, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_64 :
    ltS20_boxOk 34 ⟨347, 349, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_65 :
    ltS20_boxOk 34 ⟨349, 351, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_66 :
    ltS20_boxOk 34 ⟨351, 353, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_67 :
    ltS20_boxOk 34 ⟨353, 355, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_68 :
    ltS20_boxOk 34 ⟨355, 357, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_69 :
    ltS20_boxOk 34 ⟨357, 359, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_70 :
    ltS20_boxOk 34 ⟨359, 363, 8, 6, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_71 :
    ltS20_boxOk 34 ⟨363, 367, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_72 :
    ltS20_boxOk 34 ⟨367, 371, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_73 :
    ltS20_boxOk 34 ⟨371, 375, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_74 :
    ltS20_boxOk 34 ⟨375, 379, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_75 :
    ltS20_boxOk 34 ⟨379, 383, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_76 :
    ltS20_boxOk 34 ⟨383, 387, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_77 :
    ltS20_boxOk 34 ⟨387, 391, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_78 :
    ltS20_boxOk 34 ⟨391, 395, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_79 :
    ltS20_boxOk 34 ⟨395, 399, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_80 :
    ltS20_boxOk 34 ⟨399, 403, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_81 :
    ltS20_boxOk 34 ⟨403, 407, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_82 :
    ltS20_boxOk 34 ⟨407, 411, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_83 :
    ltS20_boxOk 34 ⟨411, 415, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_84 :
    ltS20_boxOk 34 ⟨415, 419, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_85 :
    ltS20_boxOk 34 ⟨419, 423, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_86 :
    ltS20_boxOk 34 ⟨423, 427, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_87 :
    ltS20_boxOk 34 ⟨427, 431, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_88 :
    ltS20_boxOk 34 ⟨431, 435, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_89 :
    ltS20_boxOk 34 ⟨435, 439, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_90 :
    ltS20_boxOk 34 ⟨439, 447, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_91 :
    ltS20_boxOk 34 ⟨447, 448, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp34_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      34 56 1
      339 8 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      34 56 1
      35 1 (ltS20_sp34_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_59 <|
  hr
private theorem ltS20_sp34_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      34 56 1
      339 8 ltS20_sp34_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp34_91 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      34 56 1
      35 1 ltS20_sp34_boxes = true :=
  ltS20_sp34_ok_s0 <|
  ltS20_sp34_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
