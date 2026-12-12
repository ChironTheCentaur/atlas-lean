/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Core

/-!
# Single Spin Chunk 1 for `[0.51185, 0.51200] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS44` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS44_sp4_0 :
    ltS44_boxOk 4 ⟨2560, 2561, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_1 :
    ltS44_boxOk 4 ⟨2561, 2563, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_2 :
    ltS44_boxOk 4 ⟨2563, 2565, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_3 :
    ltS44_boxOk 4 ⟨2565, 2569, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_4 :
    ltS44_boxOk 4 ⟨2569, 2573, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_5 :
    ltS44_boxOk 4 ⟨2573, 2577, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_6 :
    ltS44_boxOk 4 ⟨2577, 2581, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_7 :
    ltS44_boxOk 4 ⟨2581, 2585, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_8 :
    ltS44_boxOk 4 ⟨2585, 2589, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_9 :
    ltS44_boxOk 4 ⟨2589, 2593, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_10 :
    ltS44_boxOk 4 ⟨2593, 2597, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_11 :
    ltS44_boxOk 4 ⟨2597, 2601, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_12 :
    ltS44_boxOk 4 ⟨2601, 2609, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_13 :
    ltS44_boxOk 4 ⟨2609, 2617, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_14 :
    ltS44_boxOk 4 ⟨2617, 2625, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_15 :
    ltS44_boxOk 4 ⟨2625, 2633, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_16 :
    ltS44_boxOk 4 ⟨2633, 2641, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_17 :
    ltS44_boxOk 4 ⟨2641, 2649, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_18 :
    ltS44_boxOk 4 ⟨2649, 2657, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_19 :
    ltS44_boxOk 4 ⟨2657, 2665, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_20 :
    ltS44_boxOk 4 ⟨2665, 2673, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_21 :
    ltS44_boxOk 4 ⟨2673, 2681, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_22 :
    ltS44_boxOk 4 ⟨2681, 2689, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_23 :
    ltS44_boxOk 4 ⟨2689, 2697, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_24 :
    ltS44_boxOk 4 ⟨2697, 2705, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_25 :
    ltS44_boxOk 4 ⟨2705, 2713, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_26 :
    ltS44_boxOk 4 ⟨2713, 2721, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_27 :
    ltS44_boxOk 4 ⟨2721, 2729, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_28 :
    ltS44_boxOk 4 ⟨2729, 2737, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_29 :
    ltS44_boxOk 4 ⟨2737, 2745, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_30 :
    ltS44_boxOk 4 ⟨2745, 2753, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_31 :
    ltS44_boxOk 4 ⟨2753, 2761, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_32 :
    ltS44_boxOk 4 ⟨2761, 2769, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_33 :
    ltS44_boxOk 4 ⟨2769, 2777, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_34 :
    ltS44_boxOk 4 ⟨2777, 2785, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_35 :
    ltS44_boxOk 4 ⟨2785, 2793, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_36 :
    ltS44_boxOk 4 ⟨2793, 2801, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_37 :
    ltS44_boxOk 4 ⟨2801, 2809, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_38 :
    ltS44_boxOk 4 ⟨2809, 2817, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_39 :
    ltS44_boxOk 4 ⟨2817, 2825, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_40 :
    ltS44_boxOk 4 ⟨2825, 2833, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_41 :
    ltS44_boxOk 4 ⟨2833, 2841, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_42 :
    ltS44_boxOk 4 ⟨2841, 2849, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_43 :
    ltS44_boxOk 4 ⟨2849, 2857, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_44 :
    ltS44_boxOk 4 ⟨2857, 2865, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_45 :
    ltS44_boxOk 4 ⟨2865, 2873, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_46 :
    ltS44_boxOk 4 ⟨2873, 2881, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_47 :
    ltS44_boxOk 4 ⟨2881, 2889, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_48 :
    ltS44_boxOk 4 ⟨2889, 2897, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_49 :
    ltS44_boxOk 4 ⟨2897, 2905, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_50 :
    ltS44_boxOk 4 ⟨2905, 2913, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_51 :
    ltS44_boxOk 4 ⟨2913, 2921, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_52 :
    ltS44_boxOk 4 ⟨2921, 2929, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_53 :
    ltS44_boxOk 4 ⟨2929, 2937, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_54 :
    ltS44_boxOk 4 ⟨2937, 2945, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_55 :
    ltS44_boxOk 4 ⟨2945, 2953, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_56 :
    ltS44_boxOk 4 ⟨2953, 2961, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_57 :
    ltS44_boxOk 4 ⟨2961, 2969, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_58 :
    ltS44_boxOk 4 ⟨2969, 2977, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_59 :
    ltS44_boxOk 4 ⟨2977, 2985, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_60 :
    ltS44_boxOk 4 ⟨2985, 2993, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_61 :
    ltS44_boxOk 4 ⟨2993, 3001, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_62 :
    ltS44_boxOk 4 ⟨3001, 3009, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_63 :
    ltS44_boxOk 4 ⟨3009, 3017, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_64 :
    ltS44_boxOk 4 ⟨3017, 3025, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_65 :
    ltS44_boxOk 4 ⟨3025, 3033, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_66 :
    ltS44_boxOk 4 ⟨3033, 3041, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_67 :
    ltS44_boxOk 4 ⟨3041, 3049, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_68 :
    ltS44_boxOk 4 ⟨3049, 3057, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_69 :
    ltS44_boxOk 4 ⟨3057, 3065, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_70 :
    ltS44_boxOk 4 ⟨3065, 3073, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_71 :
    ltS44_boxOk 4 ⟨3073, 3081, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_72 :
    ltS44_boxOk 4 ⟨3081, 3089, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_73 :
    ltS44_boxOk 4 ⟨3089, 3097, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_74 :
    ltS44_boxOk 4 ⟨3097, 3105, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_75 :
    ltS44_boxOk 4 ⟨3105, 3113, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_76 :
    ltS44_boxOk 4 ⟨3113, 3121, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_77 :
    ltS44_boxOk 4 ⟨3121, 3129, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_78 :
    ltS44_boxOk 4 ⟨3129, 3137, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_79 :
    ltS44_boxOk 4 ⟨3137, 3145, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_80 :
    ltS44_boxOk 4 ⟨3145, 3153, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_81 :
    ltS44_boxOk 4 ⟨3153, 3161, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_82 :
    ltS44_boxOk 4 ⟨3161, 3169, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_83 :
    ltS44_boxOk 4 ⟨3169, 3177, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_84 :
    ltS44_boxOk 4 ⟨3177, 3185, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_85 :
    ltS44_boxOk 4 ⟨3185, 3193, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_86 :
    ltS44_boxOk 4 ⟨3193, 3201, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_87 :
    ltS44_boxOk 4 ⟨3201, 3209, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_88 :
    ltS44_boxOk 4 ⟨3209, 3217, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_89 :
    ltS44_boxOk 4 ⟨3217, 3225, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_90 :
    ltS44_boxOk 4 ⟨3225, 3233, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_91 :
    ltS44_boxOk 4 ⟨3233, 3241, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_92 :
    ltS44_boxOk 4 ⟨3241, 3249, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_93 :
    ltS44_boxOk 4 ⟨3249, 3257, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_94 :
    ltS44_boxOk 4 ⟨3257, 3265, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_95 :
    ltS44_boxOk 4 ⟨3265, 3273, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_96 :
    ltS44_boxOk 4 ⟨3273, 3281, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_97 :
    ltS44_boxOk 4 ⟨3281, 3289, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_98 :
    ltS44_boxOk 4 ⟨3289, 3297, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_99 :
    ltS44_boxOk 4 ⟨3297, 3305, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_100 :
    ltS44_boxOk 4 ⟨3305, 3313, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_101 :
    ltS44_boxOk 4 ⟨3313, 3321, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_102 :
    ltS44_boxOk 4 ⟨3321, 3329, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_103 :
    ltS44_boxOk 4 ⟨3329, 3337, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_104 :
    ltS44_boxOk 4 ⟨3337, 3345, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_105 :
    ltS44_boxOk 4 ⟨3345, 3353, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_106 :
    ltS44_boxOk 4 ⟨3353, 3361, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_107 :
    ltS44_boxOk 4 ⟨3361, 3369, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_108 :
    ltS44_boxOk 4 ⟨3369, 3377, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_109 :
    ltS44_boxOk 4 ⟨3377, 3381, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_110 :
    ltS44_boxOk 4 ⟨3381, 3385, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_111 :
    ltS44_boxOk 4 ⟨3385, 3389, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_112 :
    ltS44_boxOk 4 ⟨3389, 3393, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_113 :
    ltS44_boxOk 4 ⟨3393, 3397, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_114 :
    ltS44_boxOk 4 ⟨3397, 3401, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_115 :
    ltS44_boxOk 4 ⟨3401, 3405, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_116 :
    ltS44_boxOk 4 ⟨3405, 3409, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_117 :
    ltS44_boxOk 4 ⟨3409, 3413, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_118 :
    ltS44_boxOk 4 ⟨3413, 3417, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_119 :
    ltS44_boxOk 4 ⟨3417, 3421, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_120 :
    ltS44_boxOk 4 ⟨3421, 3425, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_121 :
    ltS44_boxOk 4 ⟨3425, 3429, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_122 :
    ltS44_boxOk 4 ⟨3429, 3433, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_123 :
    ltS44_boxOk 4 ⟨3433, 3437, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_124 :
    ltS44_boxOk 4 ⟨3437, 3441, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_125 :
    ltS44_boxOk 4 ⟨3441, 3445, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_126 :
    ltS44_boxOk 4 ⟨3445, 3449, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_127 :
    ltS44_boxOk 4 ⟨3449, 3453, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_128 :
    ltS44_boxOk 4 ⟨3453, 3457, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_129 :
    ltS44_boxOk 4 ⟨3457, 3461, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_130 :
    ltS44_boxOk 4 ⟨3461, 3465, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_131 :
    ltS44_boxOk 4 ⟨3465, 3469, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_132 :
    ltS44_boxOk 4 ⟨3469, 3473, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_133 :
    ltS44_boxOk 4 ⟨3473, 3477, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_134 :
    ltS44_boxOk 4 ⟨3477, 3481, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_135 :
    ltS44_boxOk 4 ⟨3481, 3485, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_136 :
    ltS44_boxOk 4 ⟨3485, 3489, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_137 :
    ltS44_boxOk 4 ⟨3489, 3493, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_138 :
    ltS44_boxOk 4 ⟨3493, 3497, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_139 :
    ltS44_boxOk 4 ⟨3497, 3501, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_140 :
    ltS44_boxOk 4 ⟨3501, 3505, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_141 :
    ltS44_boxOk 4 ⟨3505, 3509, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_142 :
    ltS44_boxOk 4 ⟨3509, 3513, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_143 :
    ltS44_boxOk 4 ⟨3513, 3517, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_144 :
    ltS44_boxOk 4 ⟨3517, 3521, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_145 :
    ltS44_boxOk 4 ⟨3521, 3525, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_146 :
    ltS44_boxOk 4 ⟨3525, 3529, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_147 :
    ltS44_boxOk 4 ⟨3529, 3533, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_148 :
    ltS44_boxOk 4 ⟨3533, 3537, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_149 :
    ltS44_boxOk 4 ⟨3537, 3541, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_150 :
    ltS44_boxOk 4 ⟨3541, 3545, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_151 :
    ltS44_boxOk 4 ⟨3545, 3549, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_152 :
    ltS44_boxOk 4 ⟨3549, 3553, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_153 :
    ltS44_boxOk 4 ⟨3553, 3557, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_154 :
    ltS44_boxOk 4 ⟨3557, 3561, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_155 :
    ltS44_boxOk 4 ⟨3561, 3565, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_156 :
    ltS44_boxOk 4 ⟨3565, 3569, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_157 :
    ltS44_boxOk 4 ⟨3569, 3573, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_158 :
    ltS44_boxOk 4 ⟨3573, 3577, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_159 :
    ltS44_boxOk 4 ⟨3577, 3581, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_160 :
    ltS44_boxOk 4 ⟨3581, 3585, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_161 :
    ltS44_boxOk 4 ⟨3585, 3589, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_162 :
    ltS44_boxOk 4 ⟨3589, 3593, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_163 :
    ltS44_boxOk 4 ⟨3593, 3597, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_164 :
    ltS44_boxOk 4 ⟨3597, 3601, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_165 :
    ltS44_boxOk 4 ⟨3601, 3605, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_166 :
    ltS44_boxOk 4 ⟨3605, 3609, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_167 :
    ltS44_boxOk 4 ⟨3609, 3613, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_168 :
    ltS44_boxOk 4 ⟨3613, 3617, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_169 :
    ltS44_boxOk 4 ⟨3617, 3621, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_170 :
    ltS44_boxOk 4 ⟨3621, 3625, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_171 :
    ltS44_boxOk 4 ⟨3625, 3633, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_172 :
    ltS44_boxOk 4 ⟨3633, 3641, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_173 :
    ltS44_boxOk 4 ⟨3641, 3649, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_174 :
    ltS44_boxOk 4 ⟨3649, 3657, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_175 :
    ltS44_boxOk 4 ⟨3657, 3665, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_176 :
    ltS44_boxOk 4 ⟨3665, 3673, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_177 :
    ltS44_boxOk 4 ⟨3673, 3681, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_178 :
    ltS44_boxOk 4 ⟨3681, 3689, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_179 :
    ltS44_boxOk 4 ⟨3689, 3697, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_180 :
    ltS44_boxOk 4 ⟨3697, 3705, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_181 :
    ltS44_boxOk 4 ⟨3705, 3713, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_182 :
    ltS44_boxOk 4 ⟨3713, 3721, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_183 :
    ltS44_boxOk 4 ⟨3721, 3729, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_184 :
    ltS44_boxOk 4 ⟨3729, 3737, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_185 :
    ltS44_boxOk 4 ⟨3737, 3745, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_186 :
    ltS44_boxOk 4 ⟨3745, 3753, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_187 :
    ltS44_boxOk 4 ⟨3753, 3761, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_188 :
    ltS44_boxOk 4 ⟨3761, 3769, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_189 :
    ltS44_boxOk 4 ⟨3769, 3777, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_190 :
    ltS44_boxOk 4 ⟨3777, 3785, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_191 :
    ltS44_boxOk 4 ⟨3785, 3793, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_192 :
    ltS44_boxOk 4 ⟨3793, 3801, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_193 :
    ltS44_boxOk 4 ⟨3801, 3809, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_194 :
    ltS44_boxOk 4 ⟨3809, 3817, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_195 :
    ltS44_boxOk 4 ⟨3817, 3825, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_196 :
    ltS44_boxOk 4 ⟨3825, 3833, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_197 :
    ltS44_boxOk 4 ⟨3833, 3841, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_198 :
    ltS44_boxOk 4 ⟨3841, 3849, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_199 :
    ltS44_boxOk 4 ⟨3849, 3857, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_200 :
    ltS44_boxOk 4 ⟨3857, 3865, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_201 :
    ltS44_boxOk 4 ⟨3865, 3873, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_202 :
    ltS44_boxOk 4 ⟨3873, 3881, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_203 :
    ltS44_boxOk 4 ⟨3881, 3889, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_204 :
    ltS44_boxOk 4 ⟨3889, 3897, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_205 :
    ltS44_boxOk 4 ⟨3897, 3905, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_206 :
    ltS44_boxOk 4 ⟨3905, 3913, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_207 :
    ltS44_boxOk 4 ⟨3913, 3921, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_208 :
    ltS44_boxOk 4 ⟨3921, 3937, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_209 :
    ltS44_boxOk 4 ⟨3937, 3953, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_210 :
    ltS44_boxOk 4 ⟨3953, 3969, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_211 :
    ltS44_boxOk 4 ⟨3969, 3985, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_212 :
    ltS44_boxOk 4 ⟨3985, 4001, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_213 :
    ltS44_boxOk 4 ⟨4001, 4017, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_214 :
    ltS44_boxOk 4 ⟨4017, 4033, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_215 :
    ltS44_boxOk 4 ⟨4033, 4049, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_216 :
    ltS44_boxOk 4 ⟨4049, 4065, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_217 :
    ltS44_boxOk 4 ⟨4065, 4081, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_218 :
    ltS44_boxOk 4 ⟨4081, 4097, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_219 :
    ltS44_boxOk 4 ⟨4097, 4113, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_220 :
    ltS44_boxOk 4 ⟨4113, 4129, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_221 :
    ltS44_boxOk 4 ⟨4129, 4145, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_222 :
    ltS44_boxOk 4 ⟨4145, 4161, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_223 :
    ltS44_boxOk 4 ⟨4161, 4177, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_224 :
    ltS44_boxOk 4 ⟨4177, 4193, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_225 :
    ltS44_boxOk 4 ⟨4193, 4209, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_226 :
    ltS44_boxOk 4 ⟨4209, 4225, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_227 :
    ltS44_boxOk 4 ⟨4225, 4241, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_228 :
    ltS44_boxOk 4 ⟨4241, 4257, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_229 :
    ltS44_boxOk 4 ⟨4257, 4273, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_230 :
    ltS44_boxOk 4 ⟨4273, 4289, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_231 :
    ltS44_boxOk 4 ⟨4289, 4305, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_232 :
    ltS44_boxOk 4 ⟨4305, 4321, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_233 :
    ltS44_boxOk 4 ⟨4321, 4337, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_234 :
    ltS44_boxOk 4 ⟨4337, 4353, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_235 :
    ltS44_boxOk 4 ⟨4353, 4369, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_236 :
    ltS44_boxOk 4 ⟨4369, 4385, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_237 :
    ltS44_boxOk 4 ⟨4385, 4417, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_238 :
    ltS44_boxOk 4 ⟨4417, 4449, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_239 :
    ltS44_boxOk 4 ⟨4449, 4481, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_240 :
    ltS44_boxOk 4 ⟨4481, 4513, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_241 :
    ltS44_boxOk 4 ⟨4513, 4545, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_242 :
    ltS44_boxOk 4 ⟨4545, 4577, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_243 :
    ltS44_boxOk 4 ⟨4577, 4609, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_244 :
    ltS44_boxOk 4 ⟨4609, 4641, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_245 :
    ltS44_boxOk 4 ⟨4641, 4673, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_246 :
    ltS44_boxOk 4 ⟨4673, 4705, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_247 :
    ltS44_boxOk 4 ⟨4705, 4737, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_248 :
    ltS44_boxOk 4 ⟨4737, 4769, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_249 :
    ltS44_boxOk 4 ⟨4769, 4801, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_250 :
    ltS44_boxOk 4 ⟨4801, 4833, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_251 :
    ltS44_boxOk 4 ⟨4833, 4865, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_252 :
    ltS44_boxOk 4 ⟨4865, 4897, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_253 :
    ltS44_boxOk 4 ⟨4897, 4929, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_254 :
    ltS44_boxOk 4 ⟨4929, 4961, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_255 :
    ltS44_boxOk 4 ⟨4961, 4993, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_256 :
    ltS44_boxOk 4 ⟨4993, 5025, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_257 :
    ltS44_boxOk 4 ⟨5025, 5057, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_258 :
    ltS44_boxOk 4 ⟨5057, 5089, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_259 :
    ltS44_boxOk 4 ⟨5089, 5121, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_260 :
    ltS44_boxOk 4 ⟨5121, 5185, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_261 :
    ltS44_boxOk 4 ⟨5185, 5249, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_262 :
    ltS44_boxOk 4 ⟨5249, 5313, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_263 :
    ltS44_boxOk 4 ⟨5313, 5377, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_264 :
    ltS44_boxOk 4 ⟨5377, 5441, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_265 :
    ltS44_boxOk 4 ⟨5441, 5505, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_266 :
    ltS44_boxOk 4 ⟨5505, 5569, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_267 :
    ltS44_boxOk 4 ⟨5569, 5633, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_268 :
    ltS44_boxOk 4 ⟨5633, 5697, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_269 :
    ltS44_boxOk 4 ⟨5697, 5761, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_270 :
    ltS44_boxOk 4 ⟨5761, 5825, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_271 :
    ltS44_boxOk 4 ⟨5825, 5889, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_272 :
    ltS44_boxOk 4 ⟨5889, 5953, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_273 :
    ltS44_boxOk 4 ⟨5953, 6017, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_274 :
    ltS44_boxOk 4 ⟨6017, 6081, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_275 :
    ltS44_boxOk 4 ⟨6081, 6145, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_276 :
    ltS44_boxOk 4 ⟨6145, 6209, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_277 :
    ltS44_boxOk 4 ⟨6209, 6273, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_278 :
    ltS44_boxOk 4 ⟨6273, 6401, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_279 :
    ltS44_boxOk 4 ⟨6401, 6529, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_280 :
    ltS44_boxOk 4 ⟨6529, 6657, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_281 :
    ltS44_boxOk 4 ⟨6657, 6785, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_282 :
    ltS44_boxOk 4 ⟨6785, 6913, 512, 24, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_283 :
    ltS44_boxOk 4 ⟨6913, 7041, 512, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_284 :
    ltS44_boxOk 4 ⟨7041, 7169, 512, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_285 :
    ltS44_boxOk 4 ⟨7169, 7297, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_286 :
    ltS44_boxOk 4 ⟨7297, 7425, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_287 :
    ltS44_boxOk 4 ⟨7425, 7553, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_288 :
    ltS44_boxOk 4 ⟨7553, 7681, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_289 :
    ltS44_boxOk 4 ⟨7681, 7809, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_290 :
    ltS44_boxOk 4 ⟨7809, 7937, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_291 :
    ltS44_boxOk 4 ⟨7937, 8065, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_292 :
    ltS44_boxOk 4 ⟨8065, 8193, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_293 :
    ltS44_boxOk 4 ⟨8193, 8449, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_294 :
    ltS44_boxOk 4 ⟨8449, 8705, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_295 :
    ltS44_boxOk 4 ⟨8705, 8961, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_296 :
    ltS44_boxOk 4 ⟨8961, 9217, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_297 :
    ltS44_boxOk 4 ⟨9217, 9473, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_298 :
    ltS44_boxOk 4 ⟨9473, 9729, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_299 :
    ltS44_boxOk 4 ⟨9729, 9985, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_300 :
    ltS44_boxOk 4 ⟨9985, 10241, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_301 :
    ltS44_boxOk 4 ⟨10241, 10497, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_302 :
    ltS44_boxOk 4 ⟨10497, 10753, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_303 :
    ltS44_boxOk 4 ⟨10753, 11009, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_304 :
    ltS44_boxOk 4 ⟨11009, 11265, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_305 :
    ltS44_boxOk 4 ⟨11265, 11521, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_306 :
    ltS44_boxOk 4 ⟨11521, 12033, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_307 :
    ltS44_boxOk 4 ⟨12033, 12545, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_308 :
    ltS44_boxOk 4 ⟨12545, 13057, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_309 :
    ltS44_boxOk 4 ⟨13057, 13569, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_310 :
    ltS44_boxOk 4 ⟨13569, 14081, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_311 :
    ltS44_boxOk 4 ⟨14081, 14593, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_312 :
    ltS44_boxOk 4 ⟨14593, 15105, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_313 :
    ltS44_boxOk 4 ⟨15105, 15617, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_314 :
    ltS44_boxOk 4 ⟨15617, 16129, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_315 :
    ltS44_boxOk 4 ⟨16129, 16641, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_316 :
    ltS44_boxOk 4 ⟨16641, 17153, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_317 :
    ltS44_boxOk 4 ⟨17153, 17665, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_318 :
    ltS44_boxOk 4 ⟨17665, 18689, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_319 :
    ltS44_boxOk 4 ⟨18689, 19713, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_320 :
    ltS44_boxOk 4 ⟨19713, 20737, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_321 :
    ltS44_boxOk 4 ⟨20737, 21761, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_322 :
    ltS44_boxOk 4 ⟨21761, 22785, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_323 :
    ltS44_boxOk 4 ⟨22785, 23809, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_324 :
    ltS44_boxOk 4 ⟨23809, 24833, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_325 :
    ltS44_boxOk 4 ⟨24833, 25857, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_326 :
    ltS44_boxOk 4 ⟨25857, 26881, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_327 :
    ltS44_boxOk 4 ⟨26881, 27905, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_328 :
    ltS44_boxOk 4 ⟨27905, 28929, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_329 :
    ltS44_boxOk 4 ⟨28929, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      2985 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      5 1 (ltS44_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_59 <|
  hr
private theorem ltS44_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      3421 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      2985 512 (ltS44_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_119 <|
  hr
private theorem ltS44_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      3697 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      3421 512 (ltS44_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_179 <|
  hr
private theorem ltS44_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      4481 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      3697 512 (ltS44_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_239 <|
  hr
private theorem ltS44_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      9985 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      4481 512 (ltS44_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_299 <|
  hr
private theorem ltS44_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      9985 512 ltS44_sp4_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp4_329 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS44_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      4 60 1
      5 1 ltS44_sp4_boxes = true :=
  ltS44_sp4_ok_s0 <|
  ltS44_sp4_ok_s1 <|
  ltS44_sp4_ok_s2 <|
  ltS44_sp4_ok_s3 <|
  ltS44_sp4_ok_s4 <|
  ltS44_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
