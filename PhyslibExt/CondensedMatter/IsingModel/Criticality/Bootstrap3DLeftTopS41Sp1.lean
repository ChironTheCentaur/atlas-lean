/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS41Core

/-!
# Single Spin Chunk 1 for `[0.50975, 0.51050] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS41` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS41_sp4_0 :
    ltS41_boxOk 4 ⟨2560, 2561, 512, 28, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_1 :
    ltS41_boxOk 4 ⟨2561, 2563, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_2 :
    ltS41_boxOk 4 ⟨2563, 2565, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_3 :
    ltS41_boxOk 4 ⟨2565, 2569, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_4 :
    ltS41_boxOk 4 ⟨2569, 2573, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_5 :
    ltS41_boxOk 4 ⟨2573, 2577, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_6 :
    ltS41_boxOk 4 ⟨2577, 2581, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_7 :
    ltS41_boxOk 4 ⟨2581, 2585, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_8 :
    ltS41_boxOk 4 ⟨2585, 2589, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_9 :
    ltS41_boxOk 4 ⟨2589, 2593, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_10 :
    ltS41_boxOk 4 ⟨2593, 2597, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_11 :
    ltS41_boxOk 4 ⟨2597, 2601, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_12 :
    ltS41_boxOk 4 ⟨2601, 2609, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_13 :
    ltS41_boxOk 4 ⟨2609, 2617, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_14 :
    ltS41_boxOk 4 ⟨2617, 2625, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_15 :
    ltS41_boxOk 4 ⟨2625, 2633, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_16 :
    ltS41_boxOk 4 ⟨2633, 2641, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_17 :
    ltS41_boxOk 4 ⟨2641, 2649, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_18 :
    ltS41_boxOk 4 ⟨2649, 2657, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_19 :
    ltS41_boxOk 4 ⟨2657, 2665, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_20 :
    ltS41_boxOk 4 ⟨2665, 2673, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_21 :
    ltS41_boxOk 4 ⟨2673, 2681, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_22 :
    ltS41_boxOk 4 ⟨2681, 2689, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_23 :
    ltS41_boxOk 4 ⟨2689, 2697, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_24 :
    ltS41_boxOk 4 ⟨2697, 2705, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_25 :
    ltS41_boxOk 4 ⟨2705, 2713, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_26 :
    ltS41_boxOk 4 ⟨2713, 2721, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_27 :
    ltS41_boxOk 4 ⟨2721, 2729, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_28 :
    ltS41_boxOk 4 ⟨2729, 2737, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_29 :
    ltS41_boxOk 4 ⟨2737, 2745, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_30 :
    ltS41_boxOk 4 ⟨2745, 2753, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_31 :
    ltS41_boxOk 4 ⟨2753, 2761, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_32 :
    ltS41_boxOk 4 ⟨2761, 2769, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_33 :
    ltS41_boxOk 4 ⟨2769, 2777, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_34 :
    ltS41_boxOk 4 ⟨2777, 2785, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_35 :
    ltS41_boxOk 4 ⟨2785, 2793, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_36 :
    ltS41_boxOk 4 ⟨2793, 2801, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_37 :
    ltS41_boxOk 4 ⟨2801, 2809, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_38 :
    ltS41_boxOk 4 ⟨2809, 2817, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_39 :
    ltS41_boxOk 4 ⟨2817, 2825, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_40 :
    ltS41_boxOk 4 ⟨2825, 2833, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_41 :
    ltS41_boxOk 4 ⟨2833, 2841, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_42 :
    ltS41_boxOk 4 ⟨2841, 2849, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_43 :
    ltS41_boxOk 4 ⟨2849, 2857, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_44 :
    ltS41_boxOk 4 ⟨2857, 2865, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_45 :
    ltS41_boxOk 4 ⟨2865, 2873, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_46 :
    ltS41_boxOk 4 ⟨2873, 2881, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_47 :
    ltS41_boxOk 4 ⟨2881, 2889, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_48 :
    ltS41_boxOk 4 ⟨2889, 2897, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_49 :
    ltS41_boxOk 4 ⟨2897, 2905, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_50 :
    ltS41_boxOk 4 ⟨2905, 2913, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_51 :
    ltS41_boxOk 4 ⟨2913, 2921, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_52 :
    ltS41_boxOk 4 ⟨2921, 2929, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_53 :
    ltS41_boxOk 4 ⟨2929, 2937, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_54 :
    ltS41_boxOk 4 ⟨2937, 2945, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_55 :
    ltS41_boxOk 4 ⟨2945, 2953, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_56 :
    ltS41_boxOk 4 ⟨2953, 2961, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_57 :
    ltS41_boxOk 4 ⟨2961, 2969, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_58 :
    ltS41_boxOk 4 ⟨2969, 2977, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_59 :
    ltS41_boxOk 4 ⟨2977, 2985, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_60 :
    ltS41_boxOk 4 ⟨2985, 2993, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_61 :
    ltS41_boxOk 4 ⟨2993, 3001, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_62 :
    ltS41_boxOk 4 ⟨3001, 3009, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_63 :
    ltS41_boxOk 4 ⟨3009, 3017, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_64 :
    ltS41_boxOk 4 ⟨3017, 3025, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_65 :
    ltS41_boxOk 4 ⟨3025, 3033, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_66 :
    ltS41_boxOk 4 ⟨3033, 3041, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_67 :
    ltS41_boxOk 4 ⟨3041, 3049, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_68 :
    ltS41_boxOk 4 ⟨3049, 3057, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_69 :
    ltS41_boxOk 4 ⟨3057, 3065, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_70 :
    ltS41_boxOk 4 ⟨3065, 3073, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_71 :
    ltS41_boxOk 4 ⟨3073, 3081, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_72 :
    ltS41_boxOk 4 ⟨3081, 3089, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_73 :
    ltS41_boxOk 4 ⟨3089, 3097, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_74 :
    ltS41_boxOk 4 ⟨3097, 3105, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_75 :
    ltS41_boxOk 4 ⟨3105, 3113, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_76 :
    ltS41_boxOk 4 ⟨3113, 3121, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_77 :
    ltS41_boxOk 4 ⟨3121, 3129, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_78 :
    ltS41_boxOk 4 ⟨3129, 3137, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_79 :
    ltS41_boxOk 4 ⟨3137, 3145, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_80 :
    ltS41_boxOk 4 ⟨3145, 3153, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_81 :
    ltS41_boxOk 4 ⟨3153, 3161, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_82 :
    ltS41_boxOk 4 ⟨3161, 3169, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_83 :
    ltS41_boxOk 4 ⟨3169, 3177, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_84 :
    ltS41_boxOk 4 ⟨3177, 3185, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_85 :
    ltS41_boxOk 4 ⟨3185, 3193, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_86 :
    ltS41_boxOk 4 ⟨3193, 3201, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_87 :
    ltS41_boxOk 4 ⟨3201, 3209, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_88 :
    ltS41_boxOk 4 ⟨3209, 3217, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_89 :
    ltS41_boxOk 4 ⟨3217, 3225, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_90 :
    ltS41_boxOk 4 ⟨3225, 3233, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_91 :
    ltS41_boxOk 4 ⟨3233, 3241, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_92 :
    ltS41_boxOk 4 ⟨3241, 3249, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_93 :
    ltS41_boxOk 4 ⟨3249, 3257, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_94 :
    ltS41_boxOk 4 ⟨3257, 3265, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_95 :
    ltS41_boxOk 4 ⟨3265, 3273, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_96 :
    ltS41_boxOk 4 ⟨3273, 3281, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_97 :
    ltS41_boxOk 4 ⟨3281, 3289, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_98 :
    ltS41_boxOk 4 ⟨3289, 3297, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_99 :
    ltS41_boxOk 4 ⟨3297, 3305, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_100 :
    ltS41_boxOk 4 ⟨3305, 3313, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_101 :
    ltS41_boxOk 4 ⟨3313, 3321, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_102 :
    ltS41_boxOk 4 ⟨3321, 3329, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_103 :
    ltS41_boxOk 4 ⟨3329, 3337, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_104 :
    ltS41_boxOk 4 ⟨3337, 3345, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_105 :
    ltS41_boxOk 4 ⟨3345, 3353, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_106 :
    ltS41_boxOk 4 ⟨3353, 3361, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_107 :
    ltS41_boxOk 4 ⟨3361, 3369, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_108 :
    ltS41_boxOk 4 ⟨3369, 3377, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_109 :
    ltS41_boxOk 4 ⟨3377, 3385, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_110 :
    ltS41_boxOk 4 ⟨3385, 3393, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_111 :
    ltS41_boxOk 4 ⟨3393, 3401, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_112 :
    ltS41_boxOk 4 ⟨3401, 3409, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_113 :
    ltS41_boxOk 4 ⟨3409, 3417, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_114 :
    ltS41_boxOk 4 ⟨3417, 3425, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_115 :
    ltS41_boxOk 4 ⟨3425, 3433, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_116 :
    ltS41_boxOk 4 ⟨3433, 3441, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_117 :
    ltS41_boxOk 4 ⟨3441, 3449, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_118 :
    ltS41_boxOk 4 ⟨3449, 3457, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_119 :
    ltS41_boxOk 4 ⟨3457, 3465, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_120 :
    ltS41_boxOk 4 ⟨3465, 3473, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_121 :
    ltS41_boxOk 4 ⟨3473, 3481, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_122 :
    ltS41_boxOk 4 ⟨3481, 3489, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_123 :
    ltS41_boxOk 4 ⟨3489, 3497, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_124 :
    ltS41_boxOk 4 ⟨3497, 3505, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_125 :
    ltS41_boxOk 4 ⟨3505, 3513, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_126 :
    ltS41_boxOk 4 ⟨3513, 3521, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_127 :
    ltS41_boxOk 4 ⟨3521, 3529, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_128 :
    ltS41_boxOk 4 ⟨3529, 3537, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_129 :
    ltS41_boxOk 4 ⟨3537, 3545, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_130 :
    ltS41_boxOk 4 ⟨3545, 3553, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_131 :
    ltS41_boxOk 4 ⟨3553, 3561, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_132 :
    ltS41_boxOk 4 ⟨3561, 3569, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_133 :
    ltS41_boxOk 4 ⟨3569, 3577, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_134 :
    ltS41_boxOk 4 ⟨3577, 3585, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_135 :
    ltS41_boxOk 4 ⟨3585, 3593, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_136 :
    ltS41_boxOk 4 ⟨3593, 3601, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_137 :
    ltS41_boxOk 4 ⟨3601, 3609, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_138 :
    ltS41_boxOk 4 ⟨3609, 3617, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_139 :
    ltS41_boxOk 4 ⟨3617, 3625, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_140 :
    ltS41_boxOk 4 ⟨3625, 3633, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_141 :
    ltS41_boxOk 4 ⟨3633, 3641, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_142 :
    ltS41_boxOk 4 ⟨3641, 3649, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_143 :
    ltS41_boxOk 4 ⟨3649, 3657, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_144 :
    ltS41_boxOk 4 ⟨3657, 3665, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_145 :
    ltS41_boxOk 4 ⟨3665, 3673, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_146 :
    ltS41_boxOk 4 ⟨3673, 3681, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_147 :
    ltS41_boxOk 4 ⟨3681, 3689, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_148 :
    ltS41_boxOk 4 ⟨3689, 3697, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_149 :
    ltS41_boxOk 4 ⟨3697, 3705, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_150 :
    ltS41_boxOk 4 ⟨3705, 3713, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_151 :
    ltS41_boxOk 4 ⟨3713, 3721, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_152 :
    ltS41_boxOk 4 ⟨3721, 3729, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_153 :
    ltS41_boxOk 4 ⟨3729, 3737, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_154 :
    ltS41_boxOk 4 ⟨3737, 3745, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_155 :
    ltS41_boxOk 4 ⟨3745, 3753, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_156 :
    ltS41_boxOk 4 ⟨3753, 3761, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_157 :
    ltS41_boxOk 4 ⟨3761, 3769, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_158 :
    ltS41_boxOk 4 ⟨3769, 3777, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_159 :
    ltS41_boxOk 4 ⟨3777, 3785, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_160 :
    ltS41_boxOk 4 ⟨3785, 3793, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_161 :
    ltS41_boxOk 4 ⟨3793, 3801, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_162 :
    ltS41_boxOk 4 ⟨3801, 3809, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_163 :
    ltS41_boxOk 4 ⟨3809, 3817, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_164 :
    ltS41_boxOk 4 ⟨3817, 3825, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_165 :
    ltS41_boxOk 4 ⟨3825, 3833, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_166 :
    ltS41_boxOk 4 ⟨3833, 3841, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_167 :
    ltS41_boxOk 4 ⟨3841, 3849, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_168 :
    ltS41_boxOk 4 ⟨3849, 3857, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_169 :
    ltS41_boxOk 4 ⟨3857, 3865, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_170 :
    ltS41_boxOk 4 ⟨3865, 3873, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_171 :
    ltS41_boxOk 4 ⟨3873, 3881, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_172 :
    ltS41_boxOk 4 ⟨3881, 3889, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_173 :
    ltS41_boxOk 4 ⟨3889, 3905, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_174 :
    ltS41_boxOk 4 ⟨3905, 3921, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_175 :
    ltS41_boxOk 4 ⟨3921, 3937, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_176 :
    ltS41_boxOk 4 ⟨3937, 3953, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_177 :
    ltS41_boxOk 4 ⟨3953, 3969, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_178 :
    ltS41_boxOk 4 ⟨3969, 3985, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_179 :
    ltS41_boxOk 4 ⟨3985, 4001, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_180 :
    ltS41_boxOk 4 ⟨4001, 4017, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_181 :
    ltS41_boxOk 4 ⟨4017, 4033, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_182 :
    ltS41_boxOk 4 ⟨4033, 4049, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_183 :
    ltS41_boxOk 4 ⟨4049, 4065, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_184 :
    ltS41_boxOk 4 ⟨4065, 4081, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_185 :
    ltS41_boxOk 4 ⟨4081, 4097, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_186 :
    ltS41_boxOk 4 ⟨4097, 4113, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_187 :
    ltS41_boxOk 4 ⟨4113, 4129, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_188 :
    ltS41_boxOk 4 ⟨4129, 4145, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_189 :
    ltS41_boxOk 4 ⟨4145, 4161, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_190 :
    ltS41_boxOk 4 ⟨4161, 4177, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_191 :
    ltS41_boxOk 4 ⟨4177, 4193, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_192 :
    ltS41_boxOk 4 ⟨4193, 4209, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_193 :
    ltS41_boxOk 4 ⟨4209, 4225, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_194 :
    ltS41_boxOk 4 ⟨4225, 4241, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_195 :
    ltS41_boxOk 4 ⟨4241, 4257, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_196 :
    ltS41_boxOk 4 ⟨4257, 4273, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_197 :
    ltS41_boxOk 4 ⟨4273, 4289, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_198 :
    ltS41_boxOk 4 ⟨4289, 4305, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_199 :
    ltS41_boxOk 4 ⟨4305, 4321, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_200 :
    ltS41_boxOk 4 ⟨4321, 4337, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_201 :
    ltS41_boxOk 4 ⟨4337, 4353, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_202 :
    ltS41_boxOk 4 ⟨4353, 4369, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_203 :
    ltS41_boxOk 4 ⟨4369, 4401, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_204 :
    ltS41_boxOk 4 ⟨4401, 4433, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_205 :
    ltS41_boxOk 4 ⟨4433, 4465, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_206 :
    ltS41_boxOk 4 ⟨4465, 4497, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_207 :
    ltS41_boxOk 4 ⟨4497, 4529, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_208 :
    ltS41_boxOk 4 ⟨4529, 4561, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_209 :
    ltS41_boxOk 4 ⟨4561, 4593, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_210 :
    ltS41_boxOk 4 ⟨4593, 4625, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_211 :
    ltS41_boxOk 4 ⟨4625, 4657, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_212 :
    ltS41_boxOk 4 ⟨4657, 4689, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_213 :
    ltS41_boxOk 4 ⟨4689, 4721, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_214 :
    ltS41_boxOk 4 ⟨4721, 4753, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_215 :
    ltS41_boxOk 4 ⟨4753, 4785, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_216 :
    ltS41_boxOk 4 ⟨4785, 4817, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_217 :
    ltS41_boxOk 4 ⟨4817, 4849, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_218 :
    ltS41_boxOk 4 ⟨4849, 4881, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_219 :
    ltS41_boxOk 4 ⟨4881, 4913, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_220 :
    ltS41_boxOk 4 ⟨4913, 4945, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_221 :
    ltS41_boxOk 4 ⟨4945, 4977, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_222 :
    ltS41_boxOk 4 ⟨4977, 5009, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_223 :
    ltS41_boxOk 4 ⟨5009, 5041, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_224 :
    ltS41_boxOk 4 ⟨5041, 5073, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_225 :
    ltS41_boxOk 4 ⟨5073, 5105, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_226 :
    ltS41_boxOk 4 ⟨5105, 5169, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_227 :
    ltS41_boxOk 4 ⟨5169, 5233, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_228 :
    ltS41_boxOk 4 ⟨5233, 5297, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_229 :
    ltS41_boxOk 4 ⟨5297, 5361, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_230 :
    ltS41_boxOk 4 ⟨5361, 5425, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_231 :
    ltS41_boxOk 4 ⟨5425, 5489, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_232 :
    ltS41_boxOk 4 ⟨5489, 5553, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_233 :
    ltS41_boxOk 4 ⟨5553, 5617, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_234 :
    ltS41_boxOk 4 ⟨5617, 5681, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_235 :
    ltS41_boxOk 4 ⟨5681, 5745, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_236 :
    ltS41_boxOk 4 ⟨5745, 5809, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_237 :
    ltS41_boxOk 4 ⟨5809, 5873, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_238 :
    ltS41_boxOk 4 ⟨5873, 5937, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_239 :
    ltS41_boxOk 4 ⟨5937, 6001, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_240 :
    ltS41_boxOk 4 ⟨6001, 6065, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_241 :
    ltS41_boxOk 4 ⟨6065, 6129, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_242 :
    ltS41_boxOk 4 ⟨6129, 6193, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_243 :
    ltS41_boxOk 4 ⟨6193, 6257, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_244 :
    ltS41_boxOk 4 ⟨6257, 6385, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_245 :
    ltS41_boxOk 4 ⟨6385, 6513, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_246 :
    ltS41_boxOk 4 ⟨6513, 6641, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_247 :
    ltS41_boxOk 4 ⟨6641, 6769, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_248 :
    ltS41_boxOk 4 ⟨6769, 6897, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_249 :
    ltS41_boxOk 4 ⟨6897, 7025, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_250 :
    ltS41_boxOk 4 ⟨7025, 7153, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_251 :
    ltS41_boxOk 4 ⟨7153, 7281, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_252 :
    ltS41_boxOk 4 ⟨7281, 7409, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_253 :
    ltS41_boxOk 4 ⟨7409, 7537, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_254 :
    ltS41_boxOk 4 ⟨7537, 7665, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_255 :
    ltS41_boxOk 4 ⟨7665, 7793, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_256 :
    ltS41_boxOk 4 ⟨7793, 7921, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_257 :
    ltS41_boxOk 4 ⟨7921, 8049, 512, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_258 :
    ltS41_boxOk 4 ⟨8049, 8177, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_259 :
    ltS41_boxOk 4 ⟨8177, 8433, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_260 :
    ltS41_boxOk 4 ⟨8433, 8689, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_261 :
    ltS41_boxOk 4 ⟨8689, 8945, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_262 :
    ltS41_boxOk 4 ⟨8945, 9201, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_263 :
    ltS41_boxOk 4 ⟨9201, 9457, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_264 :
    ltS41_boxOk 4 ⟨9457, 9713, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_265 :
    ltS41_boxOk 4 ⟨9713, 9969, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_266 :
    ltS41_boxOk 4 ⟨9969, 10225, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_267 :
    ltS41_boxOk 4 ⟨10225, 10481, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_268 :
    ltS41_boxOk 4 ⟨10481, 10737, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_269 :
    ltS41_boxOk 4 ⟨10737, 10993, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_270 :
    ltS41_boxOk 4 ⟨10993, 11249, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_271 :
    ltS41_boxOk 4 ⟨11249, 11505, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_272 :
    ltS41_boxOk 4 ⟨11505, 12017, 512, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_273 :
    ltS41_boxOk 4 ⟨12017, 12529, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_274 :
    ltS41_boxOk 4 ⟨12529, 13041, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_275 :
    ltS41_boxOk 4 ⟨13041, 13553, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_276 :
    ltS41_boxOk 4 ⟨13553, 14065, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_277 :
    ltS41_boxOk 4 ⟨14065, 14577, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_278 :
    ltS41_boxOk 4 ⟨14577, 15089, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_279 :
    ltS41_boxOk 4 ⟨15089, 15601, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_280 :
    ltS41_boxOk 4 ⟨15601, 16113, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_281 :
    ltS41_boxOk 4 ⟨16113, 16625, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_282 :
    ltS41_boxOk 4 ⟨16625, 17137, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_283 :
    ltS41_boxOk 4 ⟨17137, 17649, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_284 :
    ltS41_boxOk 4 ⟨17649, 18673, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_285 :
    ltS41_boxOk 4 ⟨18673, 19697, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_286 :
    ltS41_boxOk 4 ⟨19697, 20721, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_287 :
    ltS41_boxOk 4 ⟨20721, 21745, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_288 :
    ltS41_boxOk 4 ⟨21745, 22769, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_289 :
    ltS41_boxOk 4 ⟨22769, 23793, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_290 :
    ltS41_boxOk 4 ⟨23793, 24817, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_291 :
    ltS41_boxOk 4 ⟨24817, 25841, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_292 :
    ltS41_boxOk 4 ⟨25841, 26865, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_293 :
    ltS41_boxOk 4 ⟨26865, 27889, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_294 :
    ltS41_boxOk 4 ⟨27889, 28913, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_295 :
    ltS41_boxOk 4 ⟨28913, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      4 60 1
      2985 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      4 60 1
      5 1 (ltS41_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_59 <|
  hr
private theorem ltS41_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      4 60 1
      3465 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      4 60 1
      2985 512 (ltS41_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_119 <|
  hr
private theorem ltS41_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      4 60 1
      4001 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      4 60 1
      3465 512 (ltS41_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_179 <|
  hr
private theorem ltS41_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      4 60 1
      6001 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      4 60 1
      4001 512 (ltS41_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_239 <|
  hr
private theorem ltS41_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      4 60 1
      6001 512 ltS41_sp4_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp4_295 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS41_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      4 60 1
      5 1 ltS41_sp4_boxes = true :=
  ltS41_sp4_ok_s0 <|
  ltS41_sp4_ok_s1 <|
  ltS41_sp4_ok_s2 <|
  ltS41_sp4_ok_s3 <|
  ltS41_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
