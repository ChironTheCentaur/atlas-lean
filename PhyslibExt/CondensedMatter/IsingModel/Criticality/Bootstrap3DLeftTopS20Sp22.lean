/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 22 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [46..48]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp46_0 :
    ltS20_boxOk 46 ⟨752, 753, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_1 :
    ltS20_boxOk 46 ⟨753, 754, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_2 :
    ltS20_boxOk 46 ⟨754, 755, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_3 :
    ltS20_boxOk 46 ⟨755, 756, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_4 :
    ltS20_boxOk 46 ⟨756, 757, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_5 :
    ltS20_boxOk 46 ⟨757, 758, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_6 :
    ltS20_boxOk 46 ⟨758, 759, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_7 :
    ltS20_boxOk 46 ⟨759, 760, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_8 :
    ltS20_boxOk 46 ⟨760, 761, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_9 :
    ltS20_boxOk 46 ⟨761, 762, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_10 :
    ltS20_boxOk 46 ⟨762, 763, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_11 :
    ltS20_boxOk 46 ⟨763, 764, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_12 :
    ltS20_boxOk 46 ⟨764, 765, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_13 :
    ltS20_boxOk 46 ⟨765, 766, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_14 :
    ltS20_boxOk 46 ⟨766, 767, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_15 :
    ltS20_boxOk 46 ⟨767, 769, 16, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_16 :
    ltS20_boxOk 46 ⟨769, 771, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_17 :
    ltS20_boxOk 46 ⟨771, 773, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_18 :
    ltS20_boxOk 46 ⟨773, 775, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_19 :
    ltS20_boxOk 46 ⟨775, 777, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_20 :
    ltS20_boxOk 46 ⟨777, 779, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_21 :
    ltS20_boxOk 46 ⟨779, 781, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_22 :
    ltS20_boxOk 46 ⟨781, 783, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_23 :
    ltS20_boxOk 46 ⟨783, 785, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_24 :
    ltS20_boxOk 46 ⟨785, 787, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_25 :
    ltS20_boxOk 46 ⟨787, 789, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_26 :
    ltS20_boxOk 46 ⟨789, 791, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_27 :
    ltS20_boxOk 46 ⟨791, 793, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_28 :
    ltS20_boxOk 46 ⟨793, 795, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_29 :
    ltS20_boxOk 46 ⟨795, 797, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_30 :
    ltS20_boxOk 46 ⟨797, 799, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_31 :
    ltS20_boxOk 46 ⟨799, 801, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_32 :
    ltS20_boxOk 46 ⟨801, 803, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_33 :
    ltS20_boxOk 46 ⟨803, 805, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_34 :
    ltS20_boxOk 46 ⟨805, 807, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_35 :
    ltS20_boxOk 46 ⟨807, 809, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_36 :
    ltS20_boxOk 46 ⟨809, 811, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_37 :
    ltS20_boxOk 46 ⟨811, 813, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_38 :
    ltS20_boxOk 46 ⟨813, 815, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_39 :
    ltS20_boxOk 46 ⟨815, 817, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_40 :
    ltS20_boxOk 46 ⟨817, 821, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_41 :
    ltS20_boxOk 46 ⟨821, 825, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_42 :
    ltS20_boxOk 46 ⟨825, 829, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_43 :
    ltS20_boxOk 46 ⟨829, 833, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_44 :
    ltS20_boxOk 46 ⟨833, 837, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_45 :
    ltS20_boxOk 46 ⟨837, 841, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_46 :
    ltS20_boxOk 46 ⟨841, 845, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_47 :
    ltS20_boxOk 46 ⟨845, 849, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_48 :
    ltS20_boxOk 46 ⟨849, 853, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_49 :
    ltS20_boxOk 46 ⟨853, 857, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_50 :
    ltS20_boxOk 46 ⟨857, 861, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_51 :
    ltS20_boxOk 46 ⟨861, 865, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_52 :
    ltS20_boxOk 46 ⟨865, 869, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_53 :
    ltS20_boxOk 46 ⟨869, 873, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_54 :
    ltS20_boxOk 46 ⟨873, 877, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_55 :
    ltS20_boxOk 46 ⟨877, 881, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_56 :
    ltS20_boxOk 46 ⟨881, 885, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_57 :
    ltS20_boxOk 46 ⟨885, 889, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp46_58 :
    ltS20_boxOk 46 ⟨889, 896, 16, 1, 1, 1⟩ = true := by
  decide +kernel
theorem ltS20_sp46_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      46 56 1 47 1 ltS20_sp46_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp46_58 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS20_sp48_0 :
    ltS20_boxOk 48 ⟨784, 785, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_1 :
    ltS20_boxOk 48 ⟨785, 786, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_2 :
    ltS20_boxOk 48 ⟨786, 787, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_3 :
    ltS20_boxOk 48 ⟨787, 788, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_4 :
    ltS20_boxOk 48 ⟨788, 789, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_5 :
    ltS20_boxOk 48 ⟨789, 790, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_6 :
    ltS20_boxOk 48 ⟨790, 791, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_7 :
    ltS20_boxOk 48 ⟨791, 792, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_8 :
    ltS20_boxOk 48 ⟨792, 793, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_9 :
    ltS20_boxOk 48 ⟨793, 794, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_10 :
    ltS20_boxOk 48 ⟨794, 795, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_11 :
    ltS20_boxOk 48 ⟨795, 796, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_12 :
    ltS20_boxOk 48 ⟨796, 797, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_13 :
    ltS20_boxOk 48 ⟨797, 798, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_14 :
    ltS20_boxOk 48 ⟨399, 400, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_15 :
    ltS20_boxOk 48 ⟨400, 401, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_16 :
    ltS20_boxOk 48 ⟨401, 402, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_17 :
    ltS20_boxOk 48 ⟨402, 403, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_18 :
    ltS20_boxOk 48 ⟨403, 404, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_19 :
    ltS20_boxOk 48 ⟨404, 405, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_20 :
    ltS20_boxOk 48 ⟨405, 406, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_21 :
    ltS20_boxOk 48 ⟨406, 407, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_22 :
    ltS20_boxOk 48 ⟨407, 408, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_23 :
    ltS20_boxOk 48 ⟨408, 409, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_24 :
    ltS20_boxOk 48 ⟨409, 410, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_25 :
    ltS20_boxOk 48 ⟨410, 411, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_26 :
    ltS20_boxOk 48 ⟨411, 412, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_27 :
    ltS20_boxOk 48 ⟨412, 413, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_28 :
    ltS20_boxOk 48 ⟨413, 414, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_29 :
    ltS20_boxOk 48 ⟨414, 415, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_30 :
    ltS20_boxOk 48 ⟨415, 416, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_31 :
    ltS20_boxOk 48 ⟨416, 417, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_32 :
    ltS20_boxOk 48 ⟨417, 418, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_33 :
    ltS20_boxOk 48 ⟨418, 419, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_34 :
    ltS20_boxOk 48 ⟨419, 420, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_35 :
    ltS20_boxOk 48 ⟨420, 421, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_36 :
    ltS20_boxOk 48 ⟨421, 422, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_37 :
    ltS20_boxOk 48 ⟨422, 423, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_38 :
    ltS20_boxOk 48 ⟨423, 424, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_39 :
    ltS20_boxOk 48 ⟨212, 213, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_40 :
    ltS20_boxOk 48 ⟨213, 214, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_41 :
    ltS20_boxOk 48 ⟨214, 215, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_42 :
    ltS20_boxOk 48 ⟨215, 216, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_43 :
    ltS20_boxOk 48 ⟨216, 217, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_44 :
    ltS20_boxOk 48 ⟨217, 218, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_45 :
    ltS20_boxOk 48 ⟨218, 219, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_46 :
    ltS20_boxOk 48 ⟨219, 220, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_47 :
    ltS20_boxOk 48 ⟨220, 221, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_48 :
    ltS20_boxOk 48 ⟨221, 222, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_49 :
    ltS20_boxOk 48 ⟨222, 223, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp48_50 :
    ltS20_boxOk 48 ⟨223, 224, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem ltS20_sp48_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      48 56 1 49 1 ltS20_sp48_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp48_50 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
