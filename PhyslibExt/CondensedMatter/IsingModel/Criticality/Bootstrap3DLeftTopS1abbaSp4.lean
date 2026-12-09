/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaCore

/-!
# Single Spin Chunk 4 for `[0.501125, 0.5013125] (Δ_ε ≥ 1.0899)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS1abba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abba_sp10_0 :
    ltS1abba_boxOk 10 ⟨2816, 2817, 256, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_1 :
    ltS1abba_boxOk 10 ⟨2817, 2819, 256, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_2 :
    ltS1abba_boxOk 10 ⟨2819, 2821, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_3 :
    ltS1abba_boxOk 10 ⟨2821, 2825, 256, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_4 :
    ltS1abba_boxOk 10 ⟨2825, 2829, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_5 :
    ltS1abba_boxOk 10 ⟨2829, 2833, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_6 :
    ltS1abba_boxOk 10 ⟨2833, 2837, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_7 :
    ltS1abba_boxOk 10 ⟨2837, 2841, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_8 :
    ltS1abba_boxOk 10 ⟨2841, 2845, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_9 :
    ltS1abba_boxOk 10 ⟨2845, 2849, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_10 :
    ltS1abba_boxOk 10 ⟨2849, 2857, 256, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_11 :
    ltS1abba_boxOk 10 ⟨2857, 2865, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_12 :
    ltS1abba_boxOk 10 ⟨2865, 2873, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_13 :
    ltS1abba_boxOk 10 ⟨2873, 2881, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_14 :
    ltS1abba_boxOk 10 ⟨2881, 2889, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_15 :
    ltS1abba_boxOk 10 ⟨2889, 2897, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_16 :
    ltS1abba_boxOk 10 ⟨2897, 2905, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_17 :
    ltS1abba_boxOk 10 ⟨2905, 2913, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_18 :
    ltS1abba_boxOk 10 ⟨2913, 2921, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_19 :
    ltS1abba_boxOk 10 ⟨2921, 2929, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_20 :
    ltS1abba_boxOk 10 ⟨2929, 2937, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_21 :
    ltS1abba_boxOk 10 ⟨2937, 2945, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_22 :
    ltS1abba_boxOk 10 ⟨2945, 2953, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_23 :
    ltS1abba_boxOk 10 ⟨2953, 2961, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_24 :
    ltS1abba_boxOk 10 ⟨2961, 2969, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_25 :
    ltS1abba_boxOk 10 ⟨2969, 2985, 256, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_26 :
    ltS1abba_boxOk 10 ⟨2985, 3001, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_27 :
    ltS1abba_boxOk 10 ⟨3001, 3017, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_28 :
    ltS1abba_boxOk 10 ⟨3017, 3033, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_29 :
    ltS1abba_boxOk 10 ⟨3033, 3049, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_30 :
    ltS1abba_boxOk 10 ⟨3049, 3065, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_31 :
    ltS1abba_boxOk 10 ⟨3065, 3081, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_32 :
    ltS1abba_boxOk 10 ⟨3081, 3097, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_33 :
    ltS1abba_boxOk 10 ⟨3097, 3113, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_34 :
    ltS1abba_boxOk 10 ⟨3113, 3129, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_35 :
    ltS1abba_boxOk 10 ⟨3129, 3145, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_36 :
    ltS1abba_boxOk 10 ⟨3145, 3161, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_37 :
    ltS1abba_boxOk 10 ⟨3161, 3177, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_38 :
    ltS1abba_boxOk 10 ⟨3177, 3193, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_39 :
    ltS1abba_boxOk 10 ⟨3193, 3209, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_40 :
    ltS1abba_boxOk 10 ⟨3209, 3225, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_41 :
    ltS1abba_boxOk 10 ⟨3225, 3241, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_42 :
    ltS1abba_boxOk 10 ⟨3241, 3257, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_43 :
    ltS1abba_boxOk 10 ⟨3257, 3273, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_44 :
    ltS1abba_boxOk 10 ⟨3273, 3289, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_45 :
    ltS1abba_boxOk 10 ⟨3289, 3305, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_46 :
    ltS1abba_boxOk 10 ⟨3305, 3321, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_47 :
    ltS1abba_boxOk 10 ⟨3321, 3337, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_48 :
    ltS1abba_boxOk 10 ⟨3337, 3353, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_49 :
    ltS1abba_boxOk 10 ⟨3353, 3369, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_50 :
    ltS1abba_boxOk 10 ⟨3369, 3385, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_51 :
    ltS1abba_boxOk 10 ⟨3385, 3401, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_52 :
    ltS1abba_boxOk 10 ⟨3401, 3417, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_53 :
    ltS1abba_boxOk 10 ⟨3417, 3433, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_54 :
    ltS1abba_boxOk 10 ⟨3433, 3449, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_55 :
    ltS1abba_boxOk 10 ⟨3449, 3465, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_56 :
    ltS1abba_boxOk 10 ⟨3465, 3481, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_57 :
    ltS1abba_boxOk 10 ⟨3481, 3497, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_58 :
    ltS1abba_boxOk 10 ⟨3497, 3513, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_59 :
    ltS1abba_boxOk 10 ⟨3513, 3529, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_60 :
    ltS1abba_boxOk 10 ⟨3529, 3545, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_61 :
    ltS1abba_boxOk 10 ⟨3545, 3561, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_62 :
    ltS1abba_boxOk 10 ⟨3561, 3577, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_63 :
    ltS1abba_boxOk 10 ⟨3577, 3609, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_64 :
    ltS1abba_boxOk 10 ⟨3609, 3641, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_65 :
    ltS1abba_boxOk 10 ⟨3641, 3673, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_66 :
    ltS1abba_boxOk 10 ⟨3673, 3705, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_67 :
    ltS1abba_boxOk 10 ⟨3705, 3737, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_68 :
    ltS1abba_boxOk 10 ⟨3737, 3769, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_69 :
    ltS1abba_boxOk 10 ⟨3769, 3801, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_70 :
    ltS1abba_boxOk 10 ⟨3801, 3833, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_71 :
    ltS1abba_boxOk 10 ⟨3833, 3865, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_72 :
    ltS1abba_boxOk 10 ⟨3865, 3897, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_73 :
    ltS1abba_boxOk 10 ⟨3897, 3929, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_74 :
    ltS1abba_boxOk 10 ⟨3929, 3961, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_75 :
    ltS1abba_boxOk 10 ⟨3961, 3993, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_76 :
    ltS1abba_boxOk 10 ⟨3993, 4025, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_77 :
    ltS1abba_boxOk 10 ⟨4025, 4089, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_78 :
    ltS1abba_boxOk 10 ⟨4089, 4153, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_79 :
    ltS1abba_boxOk 10 ⟨4153, 4217, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_80 :
    ltS1abba_boxOk 10 ⟨4217, 4281, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_81 :
    ltS1abba_boxOk 10 ⟨4281, 4345, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_82 :
    ltS1abba_boxOk 10 ⟨4345, 4409, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_83 :
    ltS1abba_boxOk 10 ⟨4409, 4473, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_84 :
    ltS1abba_boxOk 10 ⟨4473, 4537, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_85 :
    ltS1abba_boxOk 10 ⟨4537, 4601, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_86 :
    ltS1abba_boxOk 10 ⟨4601, 4665, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_87 :
    ltS1abba_boxOk 10 ⟨4665, 4729, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_88 :
    ltS1abba_boxOk 10 ⟨4729, 4857, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_89 :
    ltS1abba_boxOk 10 ⟨4857, 4985, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_90 :
    ltS1abba_boxOk 10 ⟨4985, 5113, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_91 :
    ltS1abba_boxOk 10 ⟨5113, 5241, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_92 :
    ltS1abba_boxOk 10 ⟨5241, 5369, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_93 :
    ltS1abba_boxOk 10 ⟨5369, 5497, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_94 :
    ltS1abba_boxOk 10 ⟨5497, 5625, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_95 :
    ltS1abba_boxOk 10 ⟨5625, 5753, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_96 :
    ltS1abba_boxOk 10 ⟨5753, 5881, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_97 :
    ltS1abba_boxOk 10 ⟨5881, 6009, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_98 :
    ltS1abba_boxOk 10 ⟨6009, 6265, 256, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_99 :
    ltS1abba_boxOk 10 ⟨6265, 6521, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_100 :
    ltS1abba_boxOk 10 ⟨6521, 6777, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_101 :
    ltS1abba_boxOk 10 ⟨6777, 7033, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_102 :
    ltS1abba_boxOk 10 ⟨7033, 7289, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_103 :
    ltS1abba_boxOk 10 ⟨7289, 7545, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_104 :
    ltS1abba_boxOk 10 ⟨7545, 7801, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_105 :
    ltS1abba_boxOk 10 ⟨7801, 8057, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_106 :
    ltS1abba_boxOk 10 ⟨8057, 8313, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_107 :
    ltS1abba_boxOk 10 ⟨8313, 8569, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_108 :
    ltS1abba_boxOk 10 ⟨8569, 9081, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_109 :
    ltS1abba_boxOk 10 ⟨9081, 9593, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_110 :
    ltS1abba_boxOk 10 ⟨19186, 19833, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_111 :
    ltS1abba_boxOk 10 ⟨19833, 20480, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      10 40 1
      3529 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      10 40 1
      11 1 (ltS1abba_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_59 <|
  hr
private theorem ltS1abba_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      10 40 1
      3529 256 ltS1abba_sp10_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp10_111 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abba_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      10 40 1
      11 1 ltS1abba_sp10_boxes = true :=
  ltS1abba_sp10_ok_s0 <|
  ltS1abba_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
