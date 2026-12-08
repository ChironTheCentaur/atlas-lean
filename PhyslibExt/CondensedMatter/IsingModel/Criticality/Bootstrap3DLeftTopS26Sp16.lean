/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS26Core

/-!
# Single Spin Chunk 16 for `[0.505325, 0.505550] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [34..34]` for `ltS26` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS26_sp34_0 :
    ltS26_boxOk 34 ⟨1120, 1121, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_1 :
    ltS26_boxOk 34 ⟨1121, 1122, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_2 :
    ltS26_boxOk 34 ⟨561, 562, 16, 13, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_3 :
    ltS26_boxOk 34 ⟨562, 563, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_4 :
    ltS26_boxOk 34 ⟨563, 564, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_5 :
    ltS26_boxOk 34 ⟨564, 565, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_6 :
    ltS26_boxOk 34 ⟨565, 566, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_7 :
    ltS26_boxOk 34 ⟨566, 567, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_8 :
    ltS26_boxOk 34 ⟨567, 568, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_9 :
    ltS26_boxOk 34 ⟨568, 569, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_10 :
    ltS26_boxOk 34 ⟨569, 570, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_11 :
    ltS26_boxOk 34 ⟨570, 571, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_12 :
    ltS26_boxOk 34 ⟨571, 572, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_13 :
    ltS26_boxOk 34 ⟨572, 573, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_14 :
    ltS26_boxOk 34 ⟨573, 574, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_15 :
    ltS26_boxOk 34 ⟨574, 575, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_16 :
    ltS26_boxOk 34 ⟨575, 576, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_17 :
    ltS26_boxOk 34 ⟨576, 577, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_18 :
    ltS26_boxOk 34 ⟨577, 578, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_19 :
    ltS26_boxOk 34 ⟨578, 579, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_20 :
    ltS26_boxOk 34 ⟨579, 580, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_21 :
    ltS26_boxOk 34 ⟨580, 581, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_22 :
    ltS26_boxOk 34 ⟨581, 582, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_23 :
    ltS26_boxOk 34 ⟨291, 292, 8, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_24 :
    ltS26_boxOk 34 ⟨292, 293, 8, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_25 :
    ltS26_boxOk 34 ⟨293, 294, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_26 :
    ltS26_boxOk 34 ⟨294, 295, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_27 :
    ltS26_boxOk 34 ⟨295, 296, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_28 :
    ltS26_boxOk 34 ⟨296, 297, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_29 :
    ltS26_boxOk 34 ⟨297, 298, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_30 :
    ltS26_boxOk 34 ⟨298, 299, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_31 :
    ltS26_boxOk 34 ⟨299, 300, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_32 :
    ltS26_boxOk 34 ⟨300, 301, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_33 :
    ltS26_boxOk 34 ⟨301, 302, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_34 :
    ltS26_boxOk 34 ⟨302, 303, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_35 :
    ltS26_boxOk 34 ⟨303, 304, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_36 :
    ltS26_boxOk 34 ⟨304, 305, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_37 :
    ltS26_boxOk 34 ⟨305, 306, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_38 :
    ltS26_boxOk 34 ⟨306, 307, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_39 :
    ltS26_boxOk 34 ⟨307, 308, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_40 :
    ltS26_boxOk 34 ⟨308, 309, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_41 :
    ltS26_boxOk 34 ⟨309, 310, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_42 :
    ltS26_boxOk 34 ⟨310, 311, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_43 :
    ltS26_boxOk 34 ⟨311, 312, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_44 :
    ltS26_boxOk 34 ⟨312, 313, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_45 :
    ltS26_boxOk 34 ⟨313, 314, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_46 :
    ltS26_boxOk 34 ⟨314, 315, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_47 :
    ltS26_boxOk 34 ⟨315, 316, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_48 :
    ltS26_boxOk 34 ⟨316, 317, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_49 :
    ltS26_boxOk 34 ⟨317, 319, 8, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_50 :
    ltS26_boxOk 34 ⟨319, 321, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_51 :
    ltS26_boxOk 34 ⟨321, 323, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_52 :
    ltS26_boxOk 34 ⟨323, 325, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_53 :
    ltS26_boxOk 34 ⟨325, 327, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_54 :
    ltS26_boxOk 34 ⟨327, 329, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_55 :
    ltS26_boxOk 34 ⟨329, 331, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_56 :
    ltS26_boxOk 34 ⟨331, 333, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_57 :
    ltS26_boxOk 34 ⟨333, 335, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_58 :
    ltS26_boxOk 34 ⟨335, 337, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_59 :
    ltS26_boxOk 34 ⟨337, 339, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_60 :
    ltS26_boxOk 34 ⟨339, 341, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_61 :
    ltS26_boxOk 34 ⟨341, 343, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_62 :
    ltS26_boxOk 34 ⟨343, 345, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_63 :
    ltS26_boxOk 34 ⟨345, 347, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_64 :
    ltS26_boxOk 34 ⟨347, 349, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_65 :
    ltS26_boxOk 34 ⟨349, 351, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_66 :
    ltS26_boxOk 34 ⟨351, 353, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_67 :
    ltS26_boxOk 34 ⟨353, 355, 8, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_68 :
    ltS26_boxOk 34 ⟨355, 357, 8, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_69 :
    ltS26_boxOk 34 ⟨357, 359, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_70 :
    ltS26_boxOk 34 ⟨359, 361, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_71 :
    ltS26_boxOk 34 ⟨361, 365, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_72 :
    ltS26_boxOk 34 ⟨365, 369, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_73 :
    ltS26_boxOk 34 ⟨369, 373, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_74 :
    ltS26_boxOk 34 ⟨373, 377, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_75 :
    ltS26_boxOk 34 ⟨377, 381, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_76 :
    ltS26_boxOk 34 ⟨381, 385, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_77 :
    ltS26_boxOk 34 ⟨385, 389, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_78 :
    ltS26_boxOk 34 ⟨389, 393, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_79 :
    ltS26_boxOk 34 ⟨393, 397, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_80 :
    ltS26_boxOk 34 ⟨397, 401, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_81 :
    ltS26_boxOk 34 ⟨401, 405, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_82 :
    ltS26_boxOk 34 ⟨405, 409, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_83 :
    ltS26_boxOk 34 ⟨409, 413, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_84 :
    ltS26_boxOk 34 ⟨413, 417, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_85 :
    ltS26_boxOk 34 ⟨417, 421, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_86 :
    ltS26_boxOk 34 ⟨421, 425, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_87 :
    ltS26_boxOk 34 ⟨425, 429, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_88 :
    ltS26_boxOk 34 ⟨429, 433, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_89 :
    ltS26_boxOk 34 ⟨433, 437, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_90 :
    ltS26_boxOk 34 ⟨437, 445, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_91 :
    ltS26_boxOk 34 ⟨445, 453, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_92 :
    ltS26_boxOk 34 ⟨453, 461, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_93 :
    ltS26_boxOk 34 ⟨461, 469, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_94 :
    ltS26_boxOk 34 ⟨938, 949, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_95 :
    ltS26_boxOk 34 ⟨949, 960, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp34_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      34 60 1
      339 8 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      34 60 1
      35 1 (ltS26_sp34_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_59 <|
  hr
private theorem ltS26_sp34_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      34 60 1
      339 8 ltS26_sp34_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp34_95 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS26_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      34 60 1
      35 1 ltS26_sp34_boxes = true :=
  ltS26_sp34_ok_s0 <|
  ltS26_sp34_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
