/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 18 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [38..38]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp38_0 :
    ltS20_boxOk 38 ⟨624, 625, 16, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_1 :
    ltS20_boxOk 38 ⟨625, 626, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_2 :
    ltS20_boxOk 38 ⟨626, 627, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_3 :
    ltS20_boxOk 38 ⟨627, 628, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_4 :
    ltS20_boxOk 38 ⟨628, 629, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_5 :
    ltS20_boxOk 38 ⟨629, 630, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_6 :
    ltS20_boxOk 38 ⟨630, 631, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_7 :
    ltS20_boxOk 38 ⟨631, 632, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_8 :
    ltS20_boxOk 38 ⟨632, 633, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_9 :
    ltS20_boxOk 38 ⟨633, 634, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_10 :
    ltS20_boxOk 38 ⟨634, 635, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_11 :
    ltS20_boxOk 38 ⟨635, 636, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_12 :
    ltS20_boxOk 38 ⟨636, 637, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_13 :
    ltS20_boxOk 38 ⟨637, 638, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_14 :
    ltS20_boxOk 38 ⟨638, 639, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_15 :
    ltS20_boxOk 38 ⟨639, 640, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_16 :
    ltS20_boxOk 38 ⟨640, 641, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_17 :
    ltS20_boxOk 38 ⟨641, 642, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_18 :
    ltS20_boxOk 38 ⟨642, 643, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_19 :
    ltS20_boxOk 38 ⟨643, 645, 16, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_20 :
    ltS20_boxOk 38 ⟨645, 647, 16, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_21 :
    ltS20_boxOk 38 ⟨647, 649, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_22 :
    ltS20_boxOk 38 ⟨649, 651, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_23 :
    ltS20_boxOk 38 ⟨651, 653, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_24 :
    ltS20_boxOk 38 ⟨653, 655, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_25 :
    ltS20_boxOk 38 ⟨655, 657, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_26 :
    ltS20_boxOk 38 ⟨657, 659, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_27 :
    ltS20_boxOk 38 ⟨659, 661, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_28 :
    ltS20_boxOk 38 ⟨661, 663, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_29 :
    ltS20_boxOk 38 ⟨663, 665, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_30 :
    ltS20_boxOk 38 ⟨665, 667, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_31 :
    ltS20_boxOk 38 ⟨667, 669, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_32 :
    ltS20_boxOk 38 ⟨669, 671, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_33 :
    ltS20_boxOk 38 ⟨671, 673, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_34 :
    ltS20_boxOk 38 ⟨673, 675, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_35 :
    ltS20_boxOk 38 ⟨675, 677, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_36 :
    ltS20_boxOk 38 ⟨677, 679, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_37 :
    ltS20_boxOk 38 ⟨679, 681, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_38 :
    ltS20_boxOk 38 ⟨681, 683, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_39 :
    ltS20_boxOk 38 ⟨683, 685, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_40 :
    ltS20_boxOk 38 ⟨685, 687, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_41 :
    ltS20_boxOk 38 ⟨687, 689, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_42 :
    ltS20_boxOk 38 ⟨689, 691, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_43 :
    ltS20_boxOk 38 ⟨691, 693, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_44 :
    ltS20_boxOk 38 ⟨693, 695, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_45 :
    ltS20_boxOk 38 ⟨695, 699, 16, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_46 :
    ltS20_boxOk 38 ⟨699, 703, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_47 :
    ltS20_boxOk 38 ⟨703, 707, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_48 :
    ltS20_boxOk 38 ⟨707, 711, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_49 :
    ltS20_boxOk 38 ⟨711, 715, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_50 :
    ltS20_boxOk 38 ⟨715, 719, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_51 :
    ltS20_boxOk 38 ⟨719, 723, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_52 :
    ltS20_boxOk 38 ⟨723, 727, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_53 :
    ltS20_boxOk 38 ⟨727, 731, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_54 :
    ltS20_boxOk 38 ⟨731, 735, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_55 :
    ltS20_boxOk 38 ⟨735, 739, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_56 :
    ltS20_boxOk 38 ⟨739, 743, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_57 :
    ltS20_boxOk 38 ⟨743, 747, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_58 :
    ltS20_boxOk 38 ⟨747, 751, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_59 :
    ltS20_boxOk 38 ⟨751, 755, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_60 :
    ltS20_boxOk 38 ⟨755, 759, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_61 :
    ltS20_boxOk 38 ⟨759, 763, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_62 :
    ltS20_boxOk 38 ⟨763, 767, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_63 :
    ltS20_boxOk 38 ⟨767, 771, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_64 :
    ltS20_boxOk 38 ⟨771, 775, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_65 :
    ltS20_boxOk 38 ⟨775, 779, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_66 :
    ltS20_boxOk 38 ⟨779, 787, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_67 :
    ltS20_boxOk 38 ⟨787, 795, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_68 :
    ltS20_boxOk 38 ⟨795, 803, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_69 :
    ltS20_boxOk 38 ⟨803, 811, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_70 :
    ltS20_boxOk 38 ⟨811, 819, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_71 :
    ltS20_boxOk 38 ⟨819, 827, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_72 :
    ltS20_boxOk 38 ⟨827, 835, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_73 :
    ltS20_boxOk 38 ⟨835, 843, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_74 :
    ltS20_boxOk 38 ⟨843, 851, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_75 :
    ltS20_boxOk 38 ⟨851, 859, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_76 :
    ltS20_boxOk 38 ⟨859, 867, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_77 :
    ltS20_boxOk 38 ⟨867, 875, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_78 :
    ltS20_boxOk 38 ⟨875, 883, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp38_79 :
    ltS20_boxOk 38 ⟨883, 896, 16, 1, 1, 1⟩ = true := by
  decide +kernel
theorem ltS20_sp38_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      38 56 1 39 1 ltS20_sp38_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp38_79 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
