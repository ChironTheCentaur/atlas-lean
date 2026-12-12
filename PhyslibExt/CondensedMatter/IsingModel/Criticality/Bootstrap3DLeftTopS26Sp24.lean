/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS26Core

/-!
# Single Spin Chunk 24 for `[0.505325, 0.505550] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [50..52]` for `ltS26` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS26_sp50_0 :
    ltS26_boxOk 50 ⟨816, 817, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_1 :
    ltS26_boxOk 50 ⟨817, 818, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_2 :
    ltS26_boxOk 50 ⟨818, 819, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_3 :
    ltS26_boxOk 50 ⟨819, 820, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_4 :
    ltS26_boxOk 50 ⟨820, 821, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_5 :
    ltS26_boxOk 50 ⟨821, 822, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_6 :
    ltS26_boxOk 50 ⟨822, 823, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_7 :
    ltS26_boxOk 50 ⟨823, 824, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_8 :
    ltS26_boxOk 50 ⟨824, 825, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_9 :
    ltS26_boxOk 50 ⟨825, 826, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_10 :
    ltS26_boxOk 50 ⟨826, 827, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_11 :
    ltS26_boxOk 50 ⟨827, 828, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_12 :
    ltS26_boxOk 50 ⟨828, 829, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_13 :
    ltS26_boxOk 50 ⟨829, 831, 16, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_14 :
    ltS26_boxOk 50 ⟨831, 833, 16, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_15 :
    ltS26_boxOk 50 ⟨833, 835, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_16 :
    ltS26_boxOk 50 ⟨835, 837, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_17 :
    ltS26_boxOk 50 ⟨837, 839, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_18 :
    ltS26_boxOk 50 ⟨839, 841, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_19 :
    ltS26_boxOk 50 ⟨841, 843, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_20 :
    ltS26_boxOk 50 ⟨843, 845, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_21 :
    ltS26_boxOk 50 ⟨845, 847, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_22 :
    ltS26_boxOk 50 ⟨847, 849, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_23 :
    ltS26_boxOk 50 ⟨849, 851, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_24 :
    ltS26_boxOk 50 ⟨851, 853, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_25 :
    ltS26_boxOk 50 ⟨853, 855, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_26 :
    ltS26_boxOk 50 ⟨855, 857, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_27 :
    ltS26_boxOk 50 ⟨857, 859, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_28 :
    ltS26_boxOk 50 ⟨859, 861, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_29 :
    ltS26_boxOk 50 ⟨861, 863, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_30 :
    ltS26_boxOk 50 ⟨863, 865, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_31 :
    ltS26_boxOk 50 ⟨865, 867, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_32 :
    ltS26_boxOk 50 ⟨867, 869, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_33 :
    ltS26_boxOk 50 ⟨869, 871, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_34 :
    ltS26_boxOk 50 ⟨871, 873, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_35 :
    ltS26_boxOk 50 ⟨873, 875, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_36 :
    ltS26_boxOk 50 ⟨875, 877, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_37 :
    ltS26_boxOk 50 ⟨877, 879, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_38 :
    ltS26_boxOk 50 ⟨879, 883, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_39 :
    ltS26_boxOk 50 ⟨883, 887, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_40 :
    ltS26_boxOk 50 ⟨887, 891, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_41 :
    ltS26_boxOk 50 ⟨891, 895, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_42 :
    ltS26_boxOk 50 ⟨895, 899, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_43 :
    ltS26_boxOk 50 ⟨899, 903, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_44 :
    ltS26_boxOk 50 ⟨903, 907, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_45 :
    ltS26_boxOk 50 ⟨907, 911, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_46 :
    ltS26_boxOk 50 ⟨911, 915, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_47 :
    ltS26_boxOk 50 ⟨915, 919, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_48 :
    ltS26_boxOk 50 ⟨919, 923, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_49 :
    ltS26_boxOk 50 ⟨923, 927, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_50 :
    ltS26_boxOk 50 ⟨927, 931, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_51 :
    ltS26_boxOk 50 ⟨931, 935, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_52 :
    ltS26_boxOk 50 ⟨935, 939, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_53 :
    ltS26_boxOk 50 ⟨939, 943, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_54 :
    ltS26_boxOk 50 ⟨943, 947, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_55 :
    ltS26_boxOk 50 ⟨947, 951, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_56 :
    ltS26_boxOk 50 ⟨951, 955, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp50_57 :
    ltS26_boxOk 50 ⟨955, 960, 16, 1, 1, 1⟩ = true := by
  decide +kernel
theorem ltS26_sp50_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      50 60 1 51 1 ltS26_sp50_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp50_57 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS26_sp52_0 :
    ltS26_boxOk 52 ⟨848, 849, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_1 :
    ltS26_boxOk 52 ⟨849, 850, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_2 :
    ltS26_boxOk 52 ⟨850, 851, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_3 :
    ltS26_boxOk 52 ⟨851, 852, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_4 :
    ltS26_boxOk 52 ⟨852, 853, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_5 :
    ltS26_boxOk 52 ⟨853, 854, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_6 :
    ltS26_boxOk 52 ⟨854, 855, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_7 :
    ltS26_boxOk 52 ⟨855, 856, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_8 :
    ltS26_boxOk 52 ⟨856, 857, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_9 :
    ltS26_boxOk 52 ⟨857, 858, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_10 :
    ltS26_boxOk 52 ⟨858, 859, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_11 :
    ltS26_boxOk 52 ⟨859, 860, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_12 :
    ltS26_boxOk 52 ⟨430, 431, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_13 :
    ltS26_boxOk 52 ⟨431, 432, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_14 :
    ltS26_boxOk 52 ⟨432, 433, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_15 :
    ltS26_boxOk 52 ⟨433, 434, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_16 :
    ltS26_boxOk 52 ⟨434, 435, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_17 :
    ltS26_boxOk 52 ⟨435, 436, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_18 :
    ltS26_boxOk 52 ⟨436, 437, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_19 :
    ltS26_boxOk 52 ⟨437, 438, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_20 :
    ltS26_boxOk 52 ⟨438, 439, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_21 :
    ltS26_boxOk 52 ⟨439, 440, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_22 :
    ltS26_boxOk 52 ⟨440, 441, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_23 :
    ltS26_boxOk 52 ⟨441, 442, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_24 :
    ltS26_boxOk 52 ⟨442, 443, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_25 :
    ltS26_boxOk 52 ⟨443, 444, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_26 :
    ltS26_boxOk 52 ⟨444, 445, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_27 :
    ltS26_boxOk 52 ⟨445, 446, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_28 :
    ltS26_boxOk 52 ⟨446, 447, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_29 :
    ltS26_boxOk 52 ⟨447, 448, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_30 :
    ltS26_boxOk 52 ⟨448, 449, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_31 :
    ltS26_boxOk 52 ⟨449, 450, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_32 :
    ltS26_boxOk 52 ⟨450, 451, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_33 :
    ltS26_boxOk 52 ⟨451, 452, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_34 :
    ltS26_boxOk 52 ⟨452, 453, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_35 :
    ltS26_boxOk 52 ⟨453, 454, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_36 :
    ltS26_boxOk 52 ⟨454, 455, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_37 :
    ltS26_boxOk 52 ⟨455, 457, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_38 :
    ltS26_boxOk 52 ⟨457, 459, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_39 :
    ltS26_boxOk 52 ⟨459, 461, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_40 :
    ltS26_boxOk 52 ⟨461, 463, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_41 :
    ltS26_boxOk 52 ⟨463, 465, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_42 :
    ltS26_boxOk 52 ⟨465, 467, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_43 :
    ltS26_boxOk 52 ⟨467, 469, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_44 :
    ltS26_boxOk 52 ⟨469, 471, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_45 :
    ltS26_boxOk 52 ⟨471, 473, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_46 :
    ltS26_boxOk 52 ⟨473, 475, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_47 :
    ltS26_boxOk 52 ⟨475, 477, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_48 :
    ltS26_boxOk 52 ⟨954, 957, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp52_49 :
    ltS26_boxOk 52 ⟨957, 960, 16, 1, 1, 1⟩ = true := by
  decide +kernel
theorem ltS26_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      52 60 1 53 1 ltS26_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp52_49 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
