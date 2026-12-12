/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS55Core

/-!
# Single Spin Chunk 7 for `[0.51450, 0.51485] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..18]` for `ltS55` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS55_sp16_0 :
    ltS55_boxOk 16 ⟨544, 545, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_1 :
    ltS55_boxOk 16 ⟨545, 547, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_2 :
    ltS55_boxOk 16 ⟨547, 549, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_3 :
    ltS55_boxOk 16 ⟨549, 551, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_4 :
    ltS55_boxOk 16 ⟨551, 553, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_5 :
    ltS55_boxOk 16 ⟨553, 555, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_6 :
    ltS55_boxOk 16 ⟨555, 557, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_7 :
    ltS55_boxOk 16 ⟨557, 559, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_8 :
    ltS55_boxOk 16 ⟨559, 561, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_9 :
    ltS55_boxOk 16 ⟨561, 563, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_10 :
    ltS55_boxOk 16 ⟨563, 565, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_11 :
    ltS55_boxOk 16 ⟨565, 567, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_12 :
    ltS55_boxOk 16 ⟨567, 569, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_13 :
    ltS55_boxOk 16 ⟨569, 571, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_14 :
    ltS55_boxOk 16 ⟨571, 573, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_15 :
    ltS55_boxOk 16 ⟨573, 577, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_16 :
    ltS55_boxOk 16 ⟨577, 581, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_17 :
    ltS55_boxOk 16 ⟨581, 585, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_18 :
    ltS55_boxOk 16 ⟨585, 589, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_19 :
    ltS55_boxOk 16 ⟨589, 593, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_20 :
    ltS55_boxOk 16 ⟨593, 597, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_21 :
    ltS55_boxOk 16 ⟨597, 601, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_22 :
    ltS55_boxOk 16 ⟨601, 605, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_23 :
    ltS55_boxOk 16 ⟨605, 609, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_24 :
    ltS55_boxOk 16 ⟨609, 613, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_25 :
    ltS55_boxOk 16 ⟨613, 617, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_26 :
    ltS55_boxOk 16 ⟨617, 621, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_27 :
    ltS55_boxOk 16 ⟨621, 625, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_28 :
    ltS55_boxOk 16 ⟨625, 629, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_29 :
    ltS55_boxOk 16 ⟨629, 637, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_30 :
    ltS55_boxOk 16 ⟨637, 645, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_31 :
    ltS55_boxOk 16 ⟨645, 653, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_32 :
    ltS55_boxOk 16 ⟨653, 661, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_33 :
    ltS55_boxOk 16 ⟨661, 669, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_34 :
    ltS55_boxOk 16 ⟨669, 677, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_35 :
    ltS55_boxOk 16 ⟨677, 685, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_36 :
    ltS55_boxOk 16 ⟨685, 693, 32, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_37 :
    ltS55_boxOk 16 ⟨693, 701, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_38 :
    ltS55_boxOk 16 ⟨701, 709, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_39 :
    ltS55_boxOk 16 ⟨709, 717, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_40 :
    ltS55_boxOk 16 ⟨717, 725, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_41 :
    ltS55_boxOk 16 ⟨725, 741, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_42 :
    ltS55_boxOk 16 ⟨741, 757, 32, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_43 :
    ltS55_boxOk 16 ⟨757, 773, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_44 :
    ltS55_boxOk 16 ⟨773, 789, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_45 :
    ltS55_boxOk 16 ⟨789, 805, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_46 :
    ltS55_boxOk 16 ⟨805, 821, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_47 :
    ltS55_boxOk 16 ⟨821, 837, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_48 :
    ltS55_boxOk 16 ⟨837, 853, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_49 :
    ltS55_boxOk 16 ⟨853, 869, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_50 :
    ltS55_boxOk 16 ⟨869, 885, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_51 :
    ltS55_boxOk 16 ⟨885, 901, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_52 :
    ltS55_boxOk 16 ⟨901, 933, 32, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_53 :
    ltS55_boxOk 16 ⟨933, 965, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_54 :
    ltS55_boxOk 16 ⟨965, 997, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_55 :
    ltS55_boxOk 16 ⟨997, 1029, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_56 :
    ltS55_boxOk 16 ⟨1029, 1061, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_57 :
    ltS55_boxOk 16 ⟨1061, 1093, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_58 :
    ltS55_boxOk 16 ⟨1093, 1125, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_59 :
    ltS55_boxOk 16 ⟨1125, 1157, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_60 :
    ltS55_boxOk 16 ⟨1157, 1189, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_61 :
    ltS55_boxOk 16 ⟨1189, 1221, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_62 :
    ltS55_boxOk 16 ⟨1221, 1285, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_63 :
    ltS55_boxOk 16 ⟨1285, 1349, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_64 :
    ltS55_boxOk 16 ⟨1349, 1413, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_65 :
    ltS55_boxOk 16 ⟨1413, 1477, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_66 :
    ltS55_boxOk 16 ⟨1477, 1541, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_67 :
    ltS55_boxOk 16 ⟨1541, 1605, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_68 :
    ltS55_boxOk 16 ⟨1605, 1669, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_69 :
    ltS55_boxOk 16 ⟨1669, 1733, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_70 :
    ltS55_boxOk 16 ⟨1733, 1797, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_71 :
    ltS55_boxOk 16 ⟨3594, 3717, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp16_72 :
    ltS55_boxOk 16 ⟨3717, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS55_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      16 60 1 17 1 ltS55_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp16_72 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS55_sp18_0 :
    ltS55_boxOk 18 ⟨304, 305, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_1 :
    ltS55_boxOk 18 ⟨305, 306, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_2 :
    ltS55_boxOk 18 ⟨306, 307, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_3 :
    ltS55_boxOk 18 ⟨307, 308, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_4 :
    ltS55_boxOk 18 ⟨308, 309, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_5 :
    ltS55_boxOk 18 ⟨309, 310, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_6 :
    ltS55_boxOk 18 ⟨310, 311, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_7 :
    ltS55_boxOk 18 ⟨311, 313, 16, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_8 :
    ltS55_boxOk 18 ⟨313, 315, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_9 :
    ltS55_boxOk 18 ⟨315, 317, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_10 :
    ltS55_boxOk 18 ⟨317, 319, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_11 :
    ltS55_boxOk 18 ⟨319, 321, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_12 :
    ltS55_boxOk 18 ⟨321, 323, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_13 :
    ltS55_boxOk 18 ⟨323, 325, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_14 :
    ltS55_boxOk 18 ⟨325, 327, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_15 :
    ltS55_boxOk 18 ⟨327, 329, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_16 :
    ltS55_boxOk 18 ⟨329, 331, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_17 :
    ltS55_boxOk 18 ⟨331, 333, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_18 :
    ltS55_boxOk 18 ⟨333, 335, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_19 :
    ltS55_boxOk 18 ⟨335, 337, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_20 :
    ltS55_boxOk 18 ⟨337, 341, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_21 :
    ltS55_boxOk 18 ⟨341, 345, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_22 :
    ltS55_boxOk 18 ⟨345, 349, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_23 :
    ltS55_boxOk 18 ⟨349, 353, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_24 :
    ltS55_boxOk 18 ⟨353, 357, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_25 :
    ltS55_boxOk 18 ⟨357, 361, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_26 :
    ltS55_boxOk 18 ⟨361, 365, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_27 :
    ltS55_boxOk 18 ⟨365, 369, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_28 :
    ltS55_boxOk 18 ⟨369, 373, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_29 :
    ltS55_boxOk 18 ⟨373, 377, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_30 :
    ltS55_boxOk 18 ⟨377, 381, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_31 :
    ltS55_boxOk 18 ⟨381, 385, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_32 :
    ltS55_boxOk 18 ⟨385, 393, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_33 :
    ltS55_boxOk 18 ⟨393, 401, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_34 :
    ltS55_boxOk 18 ⟨401, 409, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_35 :
    ltS55_boxOk 18 ⟨409, 417, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_36 :
    ltS55_boxOk 18 ⟨417, 425, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_37 :
    ltS55_boxOk 18 ⟨425, 433, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_38 :
    ltS55_boxOk 18 ⟨433, 441, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_39 :
    ltS55_boxOk 18 ⟨441, 449, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_40 :
    ltS55_boxOk 18 ⟨449, 457, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_41 :
    ltS55_boxOk 18 ⟨457, 465, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_42 :
    ltS55_boxOk 18 ⟨465, 473, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_43 :
    ltS55_boxOk 18 ⟨473, 489, 16, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_44 :
    ltS55_boxOk 18 ⟨489, 505, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_45 :
    ltS55_boxOk 18 ⟨505, 521, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_46 :
    ltS55_boxOk 18 ⟨521, 537, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_47 :
    ltS55_boxOk 18 ⟨537, 553, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_48 :
    ltS55_boxOk 18 ⟨553, 569, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_49 :
    ltS55_boxOk 18 ⟨569, 585, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_50 :
    ltS55_boxOk 18 ⟨585, 601, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_51 :
    ltS55_boxOk 18 ⟨601, 617, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_52 :
    ltS55_boxOk 18 ⟨617, 633, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_53 :
    ltS55_boxOk 18 ⟨633, 665, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_54 :
    ltS55_boxOk 18 ⟨665, 697, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_55 :
    ltS55_boxOk 18 ⟨697, 729, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_56 :
    ltS55_boxOk 18 ⟨729, 761, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_57 :
    ltS55_boxOk 18 ⟨761, 793, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_58 :
    ltS55_boxOk 18 ⟨793, 825, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_59 :
    ltS55_boxOk 18 ⟨825, 857, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_60 :
    ltS55_boxOk 18 ⟨857, 889, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_61 :
    ltS55_boxOk 18 ⟨889, 921, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp18_62 :
    ltS55_boxOk 18 ⟨921, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS55_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      18 60 1 19 1 ltS55_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp18_62 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
