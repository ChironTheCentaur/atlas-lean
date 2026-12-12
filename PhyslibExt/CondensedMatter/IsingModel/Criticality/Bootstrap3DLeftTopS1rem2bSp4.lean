/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bCore

/-!
# Single Spin Chunk 4 for `[0.5028125, 0.5030] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS1rem2b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2b_sp10_0 :
    ltS1rem2b_boxOk 10 ⟨2816, 2817, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_1 :
    ltS1rem2b_boxOk 10 ⟨2817, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_2 :
    ltS1rem2b_boxOk 10 ⟨2819, 2823, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_3 :
    ltS1rem2b_boxOk 10 ⟨2823, 2827, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_4 :
    ltS1rem2b_boxOk 10 ⟨2827, 2831, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_5 :
    ltS1rem2b_boxOk 10 ⟨2831, 2835, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_6 :
    ltS1rem2b_boxOk 10 ⟨2835, 2839, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_7 :
    ltS1rem2b_boxOk 10 ⟨2839, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_8 :
    ltS1rem2b_boxOk 10 ⟨2847, 2855, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_9 :
    ltS1rem2b_boxOk 10 ⟨2855, 2863, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_10 :
    ltS1rem2b_boxOk 10 ⟨2863, 2871, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_11 :
    ltS1rem2b_boxOk 10 ⟨2871, 2879, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_12 :
    ltS1rem2b_boxOk 10 ⟨2879, 2887, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_13 :
    ltS1rem2b_boxOk 10 ⟨2887, 2895, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_14 :
    ltS1rem2b_boxOk 10 ⟨2895, 2903, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_15 :
    ltS1rem2b_boxOk 10 ⟨2903, 2911, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_16 :
    ltS1rem2b_boxOk 10 ⟨2911, 2927, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_17 :
    ltS1rem2b_boxOk 10 ⟨2927, 2943, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_18 :
    ltS1rem2b_boxOk 10 ⟨2943, 2959, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_19 :
    ltS1rem2b_boxOk 10 ⟨2959, 2975, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_20 :
    ltS1rem2b_boxOk 10 ⟨2975, 2991, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_21 :
    ltS1rem2b_boxOk 10 ⟨2991, 3007, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_22 :
    ltS1rem2b_boxOk 10 ⟨3007, 3023, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_23 :
    ltS1rem2b_boxOk 10 ⟨3023, 3039, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_24 :
    ltS1rem2b_boxOk 10 ⟨3039, 3055, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_25 :
    ltS1rem2b_boxOk 10 ⟨3055, 3071, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_26 :
    ltS1rem2b_boxOk 10 ⟨3071, 3087, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_27 :
    ltS1rem2b_boxOk 10 ⟨3087, 3103, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_28 :
    ltS1rem2b_boxOk 10 ⟨3103, 3119, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_29 :
    ltS1rem2b_boxOk 10 ⟨3119, 3151, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_30 :
    ltS1rem2b_boxOk 10 ⟨3151, 3183, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_31 :
    ltS1rem2b_boxOk 10 ⟨3183, 3215, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_32 :
    ltS1rem2b_boxOk 10 ⟨3215, 3247, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_33 :
    ltS1rem2b_boxOk 10 ⟨3247, 3279, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_34 :
    ltS1rem2b_boxOk 10 ⟨3279, 3311, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_35 :
    ltS1rem2b_boxOk 10 ⟨3311, 3343, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_36 :
    ltS1rem2b_boxOk 10 ⟨3343, 3375, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_37 :
    ltS1rem2b_boxOk 10 ⟨3375, 3407, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_38 :
    ltS1rem2b_boxOk 10 ⟨3407, 3439, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_39 :
    ltS1rem2b_boxOk 10 ⟨3439, 3471, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_40 :
    ltS1rem2b_boxOk 10 ⟨3471, 3503, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_41 :
    ltS1rem2b_boxOk 10 ⟨3503, 3535, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_42 :
    ltS1rem2b_boxOk 10 ⟨3535, 3567, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_43 :
    ltS1rem2b_boxOk 10 ⟨3567, 3599, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_44 :
    ltS1rem2b_boxOk 10 ⟨3599, 3663, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_45 :
    ltS1rem2b_boxOk 10 ⟨3663, 3727, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_46 :
    ltS1rem2b_boxOk 10 ⟨3727, 3791, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_47 :
    ltS1rem2b_boxOk 10 ⟨3791, 3855, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_48 :
    ltS1rem2b_boxOk 10 ⟨3855, 3919, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_49 :
    ltS1rem2b_boxOk 10 ⟨3919, 3983, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_50 :
    ltS1rem2b_boxOk 10 ⟨3983, 4047, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_51 :
    ltS1rem2b_boxOk 10 ⟨4047, 4111, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_52 :
    ltS1rem2b_boxOk 10 ⟨4111, 4175, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_53 :
    ltS1rem2b_boxOk 10 ⟨4175, 4239, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_54 :
    ltS1rem2b_boxOk 10 ⟨4239, 4303, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_55 :
    ltS1rem2b_boxOk 10 ⟨4303, 4367, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_56 :
    ltS1rem2b_boxOk 10 ⟨4367, 4431, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_57 :
    ltS1rem2b_boxOk 10 ⟨4431, 4559, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_58 :
    ltS1rem2b_boxOk 10 ⟨4559, 4687, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_59 :
    ltS1rem2b_boxOk 10 ⟨4687, 4815, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_60 :
    ltS1rem2b_boxOk 10 ⟨4815, 4943, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_61 :
    ltS1rem2b_boxOk 10 ⟨4943, 5071, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_62 :
    ltS1rem2b_boxOk 10 ⟨5071, 5199, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_63 :
    ltS1rem2b_boxOk 10 ⟨5199, 5327, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_64 :
    ltS1rem2b_boxOk 10 ⟨5327, 5455, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_65 :
    ltS1rem2b_boxOk 10 ⟨5455, 5583, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_66 :
    ltS1rem2b_boxOk 10 ⟨5583, 5711, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_67 :
    ltS1rem2b_boxOk 10 ⟨5711, 5967, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_68 :
    ltS1rem2b_boxOk 10 ⟨5967, 6223, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_69 :
    ltS1rem2b_boxOk 10 ⟨6223, 6479, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_70 :
    ltS1rem2b_boxOk 10 ⟨6479, 6735, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_71 :
    ltS1rem2b_boxOk 10 ⟨6735, 6991, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_72 :
    ltS1rem2b_boxOk 10 ⟨6991, 7247, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_73 :
    ltS1rem2b_boxOk 10 ⟨7247, 7503, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_74 :
    ltS1rem2b_boxOk 10 ⟨7503, 7759, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_75 :
    ltS1rem2b_boxOk 10 ⟨7759, 8015, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_76 :
    ltS1rem2b_boxOk 10 ⟨8015, 8271, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_77 :
    ltS1rem2b_boxOk 10 ⟨8271, 8783, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_78 :
    ltS1rem2b_boxOk 10 ⟨8783, 9295, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_79 :
    ltS1rem2b_boxOk 10 ⟨9295, 9807, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_80 :
    ltS1rem2b_boxOk 10 ⟨9807, 10319, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_81 :
    ltS1rem2b_boxOk 10 ⟨10319, 10831, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_82 :
    ltS1rem2b_boxOk 10 ⟨10831, 11343, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_83 :
    ltS1rem2b_boxOk 10 ⟨11343, 11855, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_84 :
    ltS1rem2b_boxOk 10 ⟨11855, 12367, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_85 :
    ltS1rem2b_boxOk 10 ⟨12367, 12879, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_86 :
    ltS1rem2b_boxOk 10 ⟨12879, 13903, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_87 :
    ltS1rem2b_boxOk 10 ⟨27806, 29263, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_88 :
    ltS1rem2b_boxOk 10 ⟨29263, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      10 60 1
      4815 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      10 60 1
      11 1 (ltS1rem2b_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_59 <|
  hr
private theorem ltS1rem2b_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      10 60 1
      4815 256 ltS1rem2b_sp10_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp10_88 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem2b_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      10 60 1
      11 1 ltS1rem2b_sp10_boxes = true :=
  ltS1rem2b_sp10_ok_s0 <|
  ltS1rem2b_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
