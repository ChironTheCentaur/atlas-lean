/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS43Core

/-!
# Single Spin Chunk 1 for `[0.51125, 0.51185] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS43` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS43_sp4_0 :
    ltS43_boxOk 4 ⟨2560, 2561, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_1 :
    ltS43_boxOk 4 ⟨2561, 2563, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_2 :
    ltS43_boxOk 4 ⟨2563, 2565, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_3 :
    ltS43_boxOk 4 ⟨2565, 2569, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_4 :
    ltS43_boxOk 4 ⟨2569, 2573, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_5 :
    ltS43_boxOk 4 ⟨2573, 2577, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_6 :
    ltS43_boxOk 4 ⟨2577, 2581, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_7 :
    ltS43_boxOk 4 ⟨2581, 2585, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_8 :
    ltS43_boxOk 4 ⟨2585, 2589, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_9 :
    ltS43_boxOk 4 ⟨2589, 2593, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_10 :
    ltS43_boxOk 4 ⟨2593, 2597, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_11 :
    ltS43_boxOk 4 ⟨2597, 2601, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_12 :
    ltS43_boxOk 4 ⟨2601, 2609, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_13 :
    ltS43_boxOk 4 ⟨2609, 2617, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_14 :
    ltS43_boxOk 4 ⟨2617, 2625, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_15 :
    ltS43_boxOk 4 ⟨2625, 2633, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_16 :
    ltS43_boxOk 4 ⟨2633, 2641, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_17 :
    ltS43_boxOk 4 ⟨2641, 2649, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_18 :
    ltS43_boxOk 4 ⟨2649, 2657, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_19 :
    ltS43_boxOk 4 ⟨2657, 2665, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_20 :
    ltS43_boxOk 4 ⟨2665, 2673, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_21 :
    ltS43_boxOk 4 ⟨2673, 2681, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_22 :
    ltS43_boxOk 4 ⟨2681, 2689, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_23 :
    ltS43_boxOk 4 ⟨2689, 2697, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_24 :
    ltS43_boxOk 4 ⟨2697, 2705, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_25 :
    ltS43_boxOk 4 ⟨2705, 2713, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_26 :
    ltS43_boxOk 4 ⟨2713, 2721, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_27 :
    ltS43_boxOk 4 ⟨2721, 2729, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_28 :
    ltS43_boxOk 4 ⟨2729, 2737, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_29 :
    ltS43_boxOk 4 ⟨2737, 2745, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_30 :
    ltS43_boxOk 4 ⟨2745, 2753, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_31 :
    ltS43_boxOk 4 ⟨2753, 2761, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_32 :
    ltS43_boxOk 4 ⟨2761, 2769, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_33 :
    ltS43_boxOk 4 ⟨2769, 2777, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_34 :
    ltS43_boxOk 4 ⟨2777, 2785, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_35 :
    ltS43_boxOk 4 ⟨2785, 2793, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_36 :
    ltS43_boxOk 4 ⟨2793, 2801, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_37 :
    ltS43_boxOk 4 ⟨2801, 2809, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_38 :
    ltS43_boxOk 4 ⟨2809, 2817, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_39 :
    ltS43_boxOk 4 ⟨2817, 2825, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_40 :
    ltS43_boxOk 4 ⟨2825, 2833, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_41 :
    ltS43_boxOk 4 ⟨2833, 2841, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_42 :
    ltS43_boxOk 4 ⟨2841, 2849, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_43 :
    ltS43_boxOk 4 ⟨2849, 2857, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_44 :
    ltS43_boxOk 4 ⟨2857, 2865, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_45 :
    ltS43_boxOk 4 ⟨2865, 2873, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_46 :
    ltS43_boxOk 4 ⟨2873, 2881, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_47 :
    ltS43_boxOk 4 ⟨2881, 2889, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_48 :
    ltS43_boxOk 4 ⟨2889, 2897, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_49 :
    ltS43_boxOk 4 ⟨2897, 2905, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_50 :
    ltS43_boxOk 4 ⟨2905, 2913, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_51 :
    ltS43_boxOk 4 ⟨2913, 2921, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_52 :
    ltS43_boxOk 4 ⟨2921, 2929, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_53 :
    ltS43_boxOk 4 ⟨2929, 2937, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_54 :
    ltS43_boxOk 4 ⟨2937, 2945, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_55 :
    ltS43_boxOk 4 ⟨2945, 2953, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_56 :
    ltS43_boxOk 4 ⟨2953, 2961, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_57 :
    ltS43_boxOk 4 ⟨2961, 2969, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_58 :
    ltS43_boxOk 4 ⟨2969, 2977, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_59 :
    ltS43_boxOk 4 ⟨2977, 2985, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_60 :
    ltS43_boxOk 4 ⟨2985, 2993, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_61 :
    ltS43_boxOk 4 ⟨2993, 3001, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_62 :
    ltS43_boxOk 4 ⟨3001, 3009, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_63 :
    ltS43_boxOk 4 ⟨3009, 3017, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_64 :
    ltS43_boxOk 4 ⟨3017, 3025, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_65 :
    ltS43_boxOk 4 ⟨3025, 3033, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_66 :
    ltS43_boxOk 4 ⟨3033, 3041, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_67 :
    ltS43_boxOk 4 ⟨3041, 3049, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_68 :
    ltS43_boxOk 4 ⟨3049, 3057, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_69 :
    ltS43_boxOk 4 ⟨3057, 3065, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_70 :
    ltS43_boxOk 4 ⟨3065, 3073, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_71 :
    ltS43_boxOk 4 ⟨3073, 3081, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_72 :
    ltS43_boxOk 4 ⟨3081, 3089, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_73 :
    ltS43_boxOk 4 ⟨3089, 3097, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_74 :
    ltS43_boxOk 4 ⟨3097, 3105, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_75 :
    ltS43_boxOk 4 ⟨3105, 3113, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_76 :
    ltS43_boxOk 4 ⟨3113, 3121, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_77 :
    ltS43_boxOk 4 ⟨3121, 3129, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_78 :
    ltS43_boxOk 4 ⟨3129, 3137, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_79 :
    ltS43_boxOk 4 ⟨3137, 3145, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_80 :
    ltS43_boxOk 4 ⟨3145, 3153, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_81 :
    ltS43_boxOk 4 ⟨3153, 3161, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_82 :
    ltS43_boxOk 4 ⟨3161, 3169, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_83 :
    ltS43_boxOk 4 ⟨3169, 3177, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_84 :
    ltS43_boxOk 4 ⟨3177, 3185, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_85 :
    ltS43_boxOk 4 ⟨3185, 3193, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_86 :
    ltS43_boxOk 4 ⟨3193, 3201, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_87 :
    ltS43_boxOk 4 ⟨3201, 3209, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_88 :
    ltS43_boxOk 4 ⟨3209, 3217, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_89 :
    ltS43_boxOk 4 ⟨3217, 3225, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_90 :
    ltS43_boxOk 4 ⟨3225, 3233, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_91 :
    ltS43_boxOk 4 ⟨3233, 3241, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_92 :
    ltS43_boxOk 4 ⟨3241, 3249, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_93 :
    ltS43_boxOk 4 ⟨3249, 3257, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_94 :
    ltS43_boxOk 4 ⟨3257, 3265, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_95 :
    ltS43_boxOk 4 ⟨3265, 3273, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_96 :
    ltS43_boxOk 4 ⟨3273, 3281, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_97 :
    ltS43_boxOk 4 ⟨3281, 3289, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_98 :
    ltS43_boxOk 4 ⟨3289, 3297, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_99 :
    ltS43_boxOk 4 ⟨3297, 3305, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_100 :
    ltS43_boxOk 4 ⟨3305, 3313, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_101 :
    ltS43_boxOk 4 ⟨3313, 3321, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_102 :
    ltS43_boxOk 4 ⟨3321, 3329, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_103 :
    ltS43_boxOk 4 ⟨3329, 3337, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_104 :
    ltS43_boxOk 4 ⟨3337, 3345, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_105 :
    ltS43_boxOk 4 ⟨3345, 3353, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_106 :
    ltS43_boxOk 4 ⟨3353, 3361, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_107 :
    ltS43_boxOk 4 ⟨3361, 3369, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_108 :
    ltS43_boxOk 4 ⟨3369, 3377, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_109 :
    ltS43_boxOk 4 ⟨3377, 3385, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_110 :
    ltS43_boxOk 4 ⟨3385, 3389, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_111 :
    ltS43_boxOk 4 ⟨3389, 3393, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_112 :
    ltS43_boxOk 4 ⟨3393, 3397, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_113 :
    ltS43_boxOk 4 ⟨3397, 3401, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_114 :
    ltS43_boxOk 4 ⟨3401, 3405, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_115 :
    ltS43_boxOk 4 ⟨3405, 3409, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_116 :
    ltS43_boxOk 4 ⟨3409, 3413, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_117 :
    ltS43_boxOk 4 ⟨3413, 3417, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_118 :
    ltS43_boxOk 4 ⟨3417, 3421, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_119 :
    ltS43_boxOk 4 ⟨3421, 3425, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_120 :
    ltS43_boxOk 4 ⟨3425, 3429, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_121 :
    ltS43_boxOk 4 ⟨3429, 3433, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_122 :
    ltS43_boxOk 4 ⟨3433, 3437, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_123 :
    ltS43_boxOk 4 ⟨3437, 3441, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_124 :
    ltS43_boxOk 4 ⟨3441, 3445, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_125 :
    ltS43_boxOk 4 ⟨3445, 3449, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_126 :
    ltS43_boxOk 4 ⟨3449, 3453, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_127 :
    ltS43_boxOk 4 ⟨3453, 3457, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_128 :
    ltS43_boxOk 4 ⟨3457, 3461, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_129 :
    ltS43_boxOk 4 ⟨3461, 3465, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_130 :
    ltS43_boxOk 4 ⟨3465, 3469, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_131 :
    ltS43_boxOk 4 ⟨3469, 3473, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_132 :
    ltS43_boxOk 4 ⟨3473, 3477, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_133 :
    ltS43_boxOk 4 ⟨3477, 3481, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_134 :
    ltS43_boxOk 4 ⟨3481, 3485, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_135 :
    ltS43_boxOk 4 ⟨3485, 3489, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_136 :
    ltS43_boxOk 4 ⟨3489, 3493, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_137 :
    ltS43_boxOk 4 ⟨3493, 3497, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_138 :
    ltS43_boxOk 4 ⟨3497, 3501, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_139 :
    ltS43_boxOk 4 ⟨3501, 3505, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_140 :
    ltS43_boxOk 4 ⟨3505, 3509, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_141 :
    ltS43_boxOk 4 ⟨3509, 3513, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_142 :
    ltS43_boxOk 4 ⟨3513, 3517, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_143 :
    ltS43_boxOk 4 ⟨3517, 3521, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_144 :
    ltS43_boxOk 4 ⟨3521, 3525, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_145 :
    ltS43_boxOk 4 ⟨3525, 3529, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_146 :
    ltS43_boxOk 4 ⟨3529, 3533, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_147 :
    ltS43_boxOk 4 ⟨3533, 3537, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_148 :
    ltS43_boxOk 4 ⟨3537, 3541, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_149 :
    ltS43_boxOk 4 ⟨3541, 3545, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_150 :
    ltS43_boxOk 4 ⟨3545, 3549, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_151 :
    ltS43_boxOk 4 ⟨3549, 3553, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_152 :
    ltS43_boxOk 4 ⟨3553, 3557, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_153 :
    ltS43_boxOk 4 ⟨3557, 3561, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_154 :
    ltS43_boxOk 4 ⟨3561, 3565, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_155 :
    ltS43_boxOk 4 ⟨3565, 3569, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_156 :
    ltS43_boxOk 4 ⟨3569, 3573, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_157 :
    ltS43_boxOk 4 ⟨3573, 3577, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_158 :
    ltS43_boxOk 4 ⟨3577, 3581, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_159 :
    ltS43_boxOk 4 ⟨3581, 3585, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_160 :
    ltS43_boxOk 4 ⟨3585, 3589, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_161 :
    ltS43_boxOk 4 ⟨3589, 3593, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_162 :
    ltS43_boxOk 4 ⟨3593, 3597, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_163 :
    ltS43_boxOk 4 ⟨3597, 3601, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_164 :
    ltS43_boxOk 4 ⟨3601, 3605, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_165 :
    ltS43_boxOk 4 ⟨3605, 3609, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_166 :
    ltS43_boxOk 4 ⟨3609, 3613, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_167 :
    ltS43_boxOk 4 ⟨3613, 3621, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_168 :
    ltS43_boxOk 4 ⟨3621, 3629, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_169 :
    ltS43_boxOk 4 ⟨3629, 3637, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_170 :
    ltS43_boxOk 4 ⟨3637, 3645, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_171 :
    ltS43_boxOk 4 ⟨3645, 3653, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_172 :
    ltS43_boxOk 4 ⟨3653, 3661, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_173 :
    ltS43_boxOk 4 ⟨3661, 3669, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_174 :
    ltS43_boxOk 4 ⟨3669, 3677, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_175 :
    ltS43_boxOk 4 ⟨3677, 3685, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_176 :
    ltS43_boxOk 4 ⟨3685, 3693, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_177 :
    ltS43_boxOk 4 ⟨3693, 3701, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_178 :
    ltS43_boxOk 4 ⟨3701, 3709, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_179 :
    ltS43_boxOk 4 ⟨3709, 3717, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_180 :
    ltS43_boxOk 4 ⟨3717, 3725, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_181 :
    ltS43_boxOk 4 ⟨3725, 3733, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_182 :
    ltS43_boxOk 4 ⟨3733, 3741, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_183 :
    ltS43_boxOk 4 ⟨3741, 3749, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_184 :
    ltS43_boxOk 4 ⟨3749, 3757, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_185 :
    ltS43_boxOk 4 ⟨3757, 3765, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_186 :
    ltS43_boxOk 4 ⟨3765, 3773, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_187 :
    ltS43_boxOk 4 ⟨3773, 3781, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_188 :
    ltS43_boxOk 4 ⟨3781, 3789, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_189 :
    ltS43_boxOk 4 ⟨3789, 3797, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_190 :
    ltS43_boxOk 4 ⟨3797, 3805, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_191 :
    ltS43_boxOk 4 ⟨3805, 3813, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_192 :
    ltS43_boxOk 4 ⟨3813, 3821, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_193 :
    ltS43_boxOk 4 ⟨3821, 3829, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_194 :
    ltS43_boxOk 4 ⟨3829, 3837, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_195 :
    ltS43_boxOk 4 ⟨3837, 3845, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_196 :
    ltS43_boxOk 4 ⟨3845, 3853, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_197 :
    ltS43_boxOk 4 ⟨3853, 3861, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_198 :
    ltS43_boxOk 4 ⟨3861, 3869, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_199 :
    ltS43_boxOk 4 ⟨3869, 3877, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_200 :
    ltS43_boxOk 4 ⟨3877, 3885, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_201 :
    ltS43_boxOk 4 ⟨3885, 3893, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_202 :
    ltS43_boxOk 4 ⟨3893, 3901, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_203 :
    ltS43_boxOk 4 ⟨3901, 3909, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_204 :
    ltS43_boxOk 4 ⟨3909, 3917, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_205 :
    ltS43_boxOk 4 ⟨3917, 3933, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_206 :
    ltS43_boxOk 4 ⟨3933, 3949, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_207 :
    ltS43_boxOk 4 ⟨3949, 3965, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_208 :
    ltS43_boxOk 4 ⟨3965, 3981, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_209 :
    ltS43_boxOk 4 ⟨3981, 3997, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_210 :
    ltS43_boxOk 4 ⟨3997, 4013, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_211 :
    ltS43_boxOk 4 ⟨4013, 4029, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_212 :
    ltS43_boxOk 4 ⟨4029, 4045, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_213 :
    ltS43_boxOk 4 ⟨4045, 4061, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_214 :
    ltS43_boxOk 4 ⟨4061, 4077, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_215 :
    ltS43_boxOk 4 ⟨4077, 4093, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_216 :
    ltS43_boxOk 4 ⟨4093, 4109, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_217 :
    ltS43_boxOk 4 ⟨4109, 4125, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_218 :
    ltS43_boxOk 4 ⟨4125, 4141, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_219 :
    ltS43_boxOk 4 ⟨4141, 4157, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_220 :
    ltS43_boxOk 4 ⟨4157, 4173, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_221 :
    ltS43_boxOk 4 ⟨4173, 4189, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_222 :
    ltS43_boxOk 4 ⟨4189, 4205, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_223 :
    ltS43_boxOk 4 ⟨4205, 4221, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_224 :
    ltS43_boxOk 4 ⟨4221, 4237, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_225 :
    ltS43_boxOk 4 ⟨4237, 4253, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_226 :
    ltS43_boxOk 4 ⟨4253, 4269, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_227 :
    ltS43_boxOk 4 ⟨4269, 4285, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_228 :
    ltS43_boxOk 4 ⟨4285, 4301, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_229 :
    ltS43_boxOk 4 ⟨4301, 4317, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_230 :
    ltS43_boxOk 4 ⟨4317, 4333, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_231 :
    ltS43_boxOk 4 ⟨4333, 4349, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_232 :
    ltS43_boxOk 4 ⟨4349, 4365, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_233 :
    ltS43_boxOk 4 ⟨4365, 4381, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_234 :
    ltS43_boxOk 4 ⟨4381, 4413, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_235 :
    ltS43_boxOk 4 ⟨4413, 4445, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_236 :
    ltS43_boxOk 4 ⟨4445, 4477, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_237 :
    ltS43_boxOk 4 ⟨4477, 4509, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_238 :
    ltS43_boxOk 4 ⟨4509, 4541, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_239 :
    ltS43_boxOk 4 ⟨4541, 4573, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_240 :
    ltS43_boxOk 4 ⟨4573, 4605, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_241 :
    ltS43_boxOk 4 ⟨4605, 4637, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_242 :
    ltS43_boxOk 4 ⟨4637, 4669, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_243 :
    ltS43_boxOk 4 ⟨4669, 4701, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_244 :
    ltS43_boxOk 4 ⟨4701, 4733, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_245 :
    ltS43_boxOk 4 ⟨4733, 4765, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_246 :
    ltS43_boxOk 4 ⟨4765, 4797, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_247 :
    ltS43_boxOk 4 ⟨4797, 4829, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_248 :
    ltS43_boxOk 4 ⟨4829, 4861, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_249 :
    ltS43_boxOk 4 ⟨4861, 4893, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_250 :
    ltS43_boxOk 4 ⟨4893, 4925, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_251 :
    ltS43_boxOk 4 ⟨4925, 4957, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_252 :
    ltS43_boxOk 4 ⟨4957, 4989, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_253 :
    ltS43_boxOk 4 ⟨4989, 5021, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_254 :
    ltS43_boxOk 4 ⟨5021, 5053, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_255 :
    ltS43_boxOk 4 ⟨5053, 5085, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_256 :
    ltS43_boxOk 4 ⟨5085, 5117, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_257 :
    ltS43_boxOk 4 ⟨5117, 5181, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_258 :
    ltS43_boxOk 4 ⟨5181, 5245, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_259 :
    ltS43_boxOk 4 ⟨5245, 5309, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_260 :
    ltS43_boxOk 4 ⟨5309, 5373, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_261 :
    ltS43_boxOk 4 ⟨5373, 5437, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_262 :
    ltS43_boxOk 4 ⟨5437, 5501, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_263 :
    ltS43_boxOk 4 ⟨5501, 5565, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_264 :
    ltS43_boxOk 4 ⟨5565, 5629, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_265 :
    ltS43_boxOk 4 ⟨5629, 5693, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_266 :
    ltS43_boxOk 4 ⟨5693, 5757, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_267 :
    ltS43_boxOk 4 ⟨5757, 5821, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_268 :
    ltS43_boxOk 4 ⟨5821, 5885, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_269 :
    ltS43_boxOk 4 ⟨5885, 5949, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_270 :
    ltS43_boxOk 4 ⟨5949, 6013, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_271 :
    ltS43_boxOk 4 ⟨6013, 6077, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_272 :
    ltS43_boxOk 4 ⟨6077, 6141, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_273 :
    ltS43_boxOk 4 ⟨6141, 6205, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_274 :
    ltS43_boxOk 4 ⟨6205, 6269, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_275 :
    ltS43_boxOk 4 ⟨6269, 6397, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_276 :
    ltS43_boxOk 4 ⟨6397, 6525, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_277 :
    ltS43_boxOk 4 ⟨6525, 6653, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_278 :
    ltS43_boxOk 4 ⟨6653, 6781, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_279 :
    ltS43_boxOk 4 ⟨6781, 6909, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_280 :
    ltS43_boxOk 4 ⟨6909, 7037, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_281 :
    ltS43_boxOk 4 ⟨7037, 7165, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_282 :
    ltS43_boxOk 4 ⟨7165, 7293, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_283 :
    ltS43_boxOk 4 ⟨7293, 7421, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_284 :
    ltS43_boxOk 4 ⟨7421, 7549, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_285 :
    ltS43_boxOk 4 ⟨7549, 7677, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_286 :
    ltS43_boxOk 4 ⟨7677, 7805, 512, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_287 :
    ltS43_boxOk 4 ⟨7805, 7933, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_288 :
    ltS43_boxOk 4 ⟨7933, 8061, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_289 :
    ltS43_boxOk 4 ⟨8061, 8189, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_290 :
    ltS43_boxOk 4 ⟨8189, 8445, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_291 :
    ltS43_boxOk 4 ⟨8445, 8701, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_292 :
    ltS43_boxOk 4 ⟨8701, 8957, 512, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_293 :
    ltS43_boxOk 4 ⟨8957, 9213, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_294 :
    ltS43_boxOk 4 ⟨9213, 9469, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_295 :
    ltS43_boxOk 4 ⟨9469, 9725, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_296 :
    ltS43_boxOk 4 ⟨9725, 9981, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_297 :
    ltS43_boxOk 4 ⟨9981, 10237, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_298 :
    ltS43_boxOk 4 ⟨10237, 10493, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_299 :
    ltS43_boxOk 4 ⟨10493, 10749, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_300 :
    ltS43_boxOk 4 ⟨10749, 11005, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_301 :
    ltS43_boxOk 4 ⟨11005, 11261, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_302 :
    ltS43_boxOk 4 ⟨11261, 11517, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_303 :
    ltS43_boxOk 4 ⟨11517, 12029, 512, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_304 :
    ltS43_boxOk 4 ⟨12029, 12541, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_305 :
    ltS43_boxOk 4 ⟨12541, 13053, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_306 :
    ltS43_boxOk 4 ⟨13053, 13565, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_307 :
    ltS43_boxOk 4 ⟨13565, 14077, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_308 :
    ltS43_boxOk 4 ⟨14077, 14589, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_309 :
    ltS43_boxOk 4 ⟨14589, 15101, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_310 :
    ltS43_boxOk 4 ⟨15101, 15613, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_311 :
    ltS43_boxOk 4 ⟨15613, 16125, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_312 :
    ltS43_boxOk 4 ⟨16125, 16637, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_313 :
    ltS43_boxOk 4 ⟨16637, 17149, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_314 :
    ltS43_boxOk 4 ⟨17149, 17661, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_315 :
    ltS43_boxOk 4 ⟨17661, 18685, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_316 :
    ltS43_boxOk 4 ⟨18685, 19709, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_317 :
    ltS43_boxOk 4 ⟨19709, 20733, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_318 :
    ltS43_boxOk 4 ⟨20733, 21757, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_319 :
    ltS43_boxOk 4 ⟨21757, 22781, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_320 :
    ltS43_boxOk 4 ⟨22781, 23805, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_321 :
    ltS43_boxOk 4 ⟨23805, 24829, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_322 :
    ltS43_boxOk 4 ⟨24829, 25853, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_323 :
    ltS43_boxOk 4 ⟨25853, 26877, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_324 :
    ltS43_boxOk 4 ⟨26877, 27901, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_325 :
    ltS43_boxOk 4 ⟨27901, 28925, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_326 :
    ltS43_boxOk 4 ⟨28925, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      2985 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      5 1 (ltS43_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_59 <|
  hr
private theorem ltS43_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      3425 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      2985 512 (ltS43_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_119 <|
  hr
private theorem ltS43_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      3717 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      3425 512 (ltS43_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_179 <|
  hr
private theorem ltS43_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      4573 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      3717 512 (ltS43_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_239 <|
  hr
private theorem ltS43_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      10749 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      4573 512 (ltS43_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_299 <|
  hr
private theorem ltS43_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      10749 512 ltS43_sp4_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp4_326 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS43_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      4 60 1
      5 1 ltS43_sp4_boxes = true :=
  ltS43_sp4_ok_s0 <|
  ltS43_sp4_ok_s1 <|
  ltS43_sp4_ok_s2 <|
  ltS43_sp4_ok_s3 <|
  ltS43_sp4_ok_s4 <|
  ltS43_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
