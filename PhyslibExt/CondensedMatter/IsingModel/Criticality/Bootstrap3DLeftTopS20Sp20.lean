/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 20 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [42..42]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp42_0 :
    ltS20_boxOk 42 ⟨688, 689, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_1 :
    ltS20_boxOk 42 ⟨689, 690, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_2 :
    ltS20_boxOk 42 ⟨690, 691, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_3 :
    ltS20_boxOk 42 ⟨691, 692, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_4 :
    ltS20_boxOk 42 ⟨692, 693, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_5 :
    ltS20_boxOk 42 ⟨693, 694, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_6 :
    ltS20_boxOk 42 ⟨694, 695, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_7 :
    ltS20_boxOk 42 ⟨695, 696, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_8 :
    ltS20_boxOk 42 ⟨696, 697, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_9 :
    ltS20_boxOk 42 ⟨697, 698, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_10 :
    ltS20_boxOk 42 ⟨698, 699, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_11 :
    ltS20_boxOk 42 ⟨699, 700, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_12 :
    ltS20_boxOk 42 ⟨700, 701, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_13 :
    ltS20_boxOk 42 ⟨701, 702, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_14 :
    ltS20_boxOk 42 ⟨702, 703, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_15 :
    ltS20_boxOk 42 ⟨703, 704, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_16 :
    ltS20_boxOk 42 ⟨704, 705, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_17 :
    ltS20_boxOk 42 ⟨705, 707, 16, 6, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_18 :
    ltS20_boxOk 42 ⟨707, 709, 16, 6, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_19 :
    ltS20_boxOk 42 ⟨709, 711, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_20 :
    ltS20_boxOk 42 ⟨711, 713, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_21 :
    ltS20_boxOk 42 ⟨713, 715, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_22 :
    ltS20_boxOk 42 ⟨715, 717, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_23 :
    ltS20_boxOk 42 ⟨717, 719, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_24 :
    ltS20_boxOk 42 ⟨719, 721, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_25 :
    ltS20_boxOk 42 ⟨721, 723, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_26 :
    ltS20_boxOk 42 ⟨723, 725, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_27 :
    ltS20_boxOk 42 ⟨725, 727, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_28 :
    ltS20_boxOk 42 ⟨727, 729, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_29 :
    ltS20_boxOk 42 ⟨729, 731, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_30 :
    ltS20_boxOk 42 ⟨731, 733, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_31 :
    ltS20_boxOk 42 ⟨733, 735, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_32 :
    ltS20_boxOk 42 ⟨735, 737, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_33 :
    ltS20_boxOk 42 ⟨737, 739, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_34 :
    ltS20_boxOk 42 ⟨739, 741, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_35 :
    ltS20_boxOk 42 ⟨741, 743, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_36 :
    ltS20_boxOk 42 ⟨743, 745, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_37 :
    ltS20_boxOk 42 ⟨745, 747, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_38 :
    ltS20_boxOk 42 ⟨747, 749, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_39 :
    ltS20_boxOk 42 ⟨749, 751, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_40 :
    ltS20_boxOk 42 ⟨751, 753, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_41 :
    ltS20_boxOk 42 ⟨753, 755, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_42 :
    ltS20_boxOk 42 ⟨755, 759, 16, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_43 :
    ltS20_boxOk 42 ⟨759, 763, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_44 :
    ltS20_boxOk 42 ⟨763, 767, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_45 :
    ltS20_boxOk 42 ⟨767, 771, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_46 :
    ltS20_boxOk 42 ⟨771, 775, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_47 :
    ltS20_boxOk 42 ⟨775, 779, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_48 :
    ltS20_boxOk 42 ⟨779, 783, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_49 :
    ltS20_boxOk 42 ⟨783, 787, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_50 :
    ltS20_boxOk 42 ⟨787, 791, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_51 :
    ltS20_boxOk 42 ⟨791, 795, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_52 :
    ltS20_boxOk 42 ⟨795, 799, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_53 :
    ltS20_boxOk 42 ⟨799, 803, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_54 :
    ltS20_boxOk 42 ⟨803, 807, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_55 :
    ltS20_boxOk 42 ⟨807, 811, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_56 :
    ltS20_boxOk 42 ⟨811, 815, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_57 :
    ltS20_boxOk 42 ⟨815, 819, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_58 :
    ltS20_boxOk 42 ⟨819, 823, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_59 :
    ltS20_boxOk 42 ⟨823, 827, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_60 :
    ltS20_boxOk 42 ⟨827, 831, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_61 :
    ltS20_boxOk 42 ⟨831, 835, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_62 :
    ltS20_boxOk 42 ⟨835, 839, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_63 :
    ltS20_boxOk 42 ⟨839, 847, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_64 :
    ltS20_boxOk 42 ⟨847, 855, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_65 :
    ltS20_boxOk 42 ⟨855, 863, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_66 :
    ltS20_boxOk 42 ⟨863, 871, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_67 :
    ltS20_boxOk 42 ⟨871, 879, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_68 :
    ltS20_boxOk 42 ⟨879, 887, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp42_69 :
    ltS20_boxOk 42 ⟨887, 896, 16, 1, 1, 1⟩ = true := by
  decide +kernel
theorem ltS20_sp42_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      42 56 1 43 1 ltS20_sp42_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp42_69 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
