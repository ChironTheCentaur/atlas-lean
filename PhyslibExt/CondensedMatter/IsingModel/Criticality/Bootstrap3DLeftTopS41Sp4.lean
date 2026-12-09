/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS41Core

/-!
# Single Spin Chunk 4 for `[0.50975, 0.51050] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS41` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS41_sp10_0 :
    ltS41_boxOk 10 ⟨2816, 2817, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_1 :
    ltS41_boxOk 10 ⟨2817, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_2 :
    ltS41_boxOk 10 ⟨2819, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_3 :
    ltS41_boxOk 10 ⟨2821, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_4 :
    ltS41_boxOk 10 ⟨2823, 2825, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_5 :
    ltS41_boxOk 10 ⟨2825, 2829, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_6 :
    ltS41_boxOk 10 ⟨2829, 2833, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_7 :
    ltS41_boxOk 10 ⟨2833, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_8 :
    ltS41_boxOk 10 ⟨2837, 2841, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_9 :
    ltS41_boxOk 10 ⟨2841, 2845, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_10 :
    ltS41_boxOk 10 ⟨2845, 2849, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_11 :
    ltS41_boxOk 10 ⟨2849, 2853, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_12 :
    ltS41_boxOk 10 ⟨2853, 2857, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_13 :
    ltS41_boxOk 10 ⟨2857, 2861, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_14 :
    ltS41_boxOk 10 ⟨2861, 2865, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_15 :
    ltS41_boxOk 10 ⟨2865, 2869, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_16 :
    ltS41_boxOk 10 ⟨2869, 2873, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_17 :
    ltS41_boxOk 10 ⟨2873, 2877, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_18 :
    ltS41_boxOk 10 ⟨2877, 2881, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_19 :
    ltS41_boxOk 10 ⟨2881, 2885, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_20 :
    ltS41_boxOk 10 ⟨2885, 2889, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_21 :
    ltS41_boxOk 10 ⟨2889, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_22 :
    ltS41_boxOk 10 ⟨2893, 2897, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_23 :
    ltS41_boxOk 10 ⟨2897, 2901, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_24 :
    ltS41_boxOk 10 ⟨2901, 2905, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_25 :
    ltS41_boxOk 10 ⟨2905, 2909, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_26 :
    ltS41_boxOk 10 ⟨2909, 2913, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_27 :
    ltS41_boxOk 10 ⟨2913, 2917, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_28 :
    ltS41_boxOk 10 ⟨2917, 2921, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_29 :
    ltS41_boxOk 10 ⟨2921, 2925, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_30 :
    ltS41_boxOk 10 ⟨2925, 2929, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_31 :
    ltS41_boxOk 10 ⟨2929, 2933, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_32 :
    ltS41_boxOk 10 ⟨2933, 2937, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_33 :
    ltS41_boxOk 10 ⟨2937, 2941, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_34 :
    ltS41_boxOk 10 ⟨2941, 2945, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_35 :
    ltS41_boxOk 10 ⟨2945, 2949, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_36 :
    ltS41_boxOk 10 ⟨2949, 2953, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_37 :
    ltS41_boxOk 10 ⟨2953, 2957, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_38 :
    ltS41_boxOk 10 ⟨2957, 2961, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_39 :
    ltS41_boxOk 10 ⟨2961, 2965, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_40 :
    ltS41_boxOk 10 ⟨2965, 2969, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_41 :
    ltS41_boxOk 10 ⟨2969, 2973, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_42 :
    ltS41_boxOk 10 ⟨2973, 2977, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_43 :
    ltS41_boxOk 10 ⟨2977, 2981, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_44 :
    ltS41_boxOk 10 ⟨2981, 2985, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_45 :
    ltS41_boxOk 10 ⟨2985, 2989, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_46 :
    ltS41_boxOk 10 ⟨2989, 2993, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_47 :
    ltS41_boxOk 10 ⟨2993, 2997, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_48 :
    ltS41_boxOk 10 ⟨2997, 3001, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_49 :
    ltS41_boxOk 10 ⟨3001, 3005, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_50 :
    ltS41_boxOk 10 ⟨3005, 3009, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_51 :
    ltS41_boxOk 10 ⟨3009, 3013, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_52 :
    ltS41_boxOk 10 ⟨3013, 3017, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_53 :
    ltS41_boxOk 10 ⟨3017, 3021, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_54 :
    ltS41_boxOk 10 ⟨3021, 3025, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_55 :
    ltS41_boxOk 10 ⟨3025, 3029, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_56 :
    ltS41_boxOk 10 ⟨3029, 3033, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_57 :
    ltS41_boxOk 10 ⟨3033, 3037, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_58 :
    ltS41_boxOk 10 ⟨3037, 3041, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_59 :
    ltS41_boxOk 10 ⟨3041, 3045, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_60 :
    ltS41_boxOk 10 ⟨3045, 3049, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_61 :
    ltS41_boxOk 10 ⟨3049, 3053, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_62 :
    ltS41_boxOk 10 ⟨3053, 3057, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_63 :
    ltS41_boxOk 10 ⟨3057, 3061, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_64 :
    ltS41_boxOk 10 ⟨3061, 3065, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_65 :
    ltS41_boxOk 10 ⟨3065, 3069, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_66 :
    ltS41_boxOk 10 ⟨3069, 3073, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_67 :
    ltS41_boxOk 10 ⟨3073, 3077, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_68 :
    ltS41_boxOk 10 ⟨3077, 3081, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_69 :
    ltS41_boxOk 10 ⟨3081, 3085, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_70 :
    ltS41_boxOk 10 ⟨3085, 3089, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_71 :
    ltS41_boxOk 10 ⟨3089, 3093, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_72 :
    ltS41_boxOk 10 ⟨3093, 3097, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_73 :
    ltS41_boxOk 10 ⟨3097, 3101, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_74 :
    ltS41_boxOk 10 ⟨3101, 3105, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_75 :
    ltS41_boxOk 10 ⟨3105, 3109, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_76 :
    ltS41_boxOk 10 ⟨3109, 3117, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_77 :
    ltS41_boxOk 10 ⟨3117, 3125, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_78 :
    ltS41_boxOk 10 ⟨3125, 3133, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_79 :
    ltS41_boxOk 10 ⟨3133, 3141, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_80 :
    ltS41_boxOk 10 ⟨3141, 3149, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_81 :
    ltS41_boxOk 10 ⟨3149, 3157, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_82 :
    ltS41_boxOk 10 ⟨3157, 3165, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_83 :
    ltS41_boxOk 10 ⟨3165, 3173, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_84 :
    ltS41_boxOk 10 ⟨3173, 3181, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_85 :
    ltS41_boxOk 10 ⟨3181, 3189, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_86 :
    ltS41_boxOk 10 ⟨3189, 3197, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_87 :
    ltS41_boxOk 10 ⟨3197, 3205, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_88 :
    ltS41_boxOk 10 ⟨3205, 3213, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_89 :
    ltS41_boxOk 10 ⟨3213, 3221, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_90 :
    ltS41_boxOk 10 ⟨3221, 3229, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_91 :
    ltS41_boxOk 10 ⟨3229, 3237, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_92 :
    ltS41_boxOk 10 ⟨3237, 3245, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_93 :
    ltS41_boxOk 10 ⟨3245, 3253, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_94 :
    ltS41_boxOk 10 ⟨3253, 3269, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_95 :
    ltS41_boxOk 10 ⟨3269, 3285, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_96 :
    ltS41_boxOk 10 ⟨3285, 3301, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_97 :
    ltS41_boxOk 10 ⟨3301, 3317, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_98 :
    ltS41_boxOk 10 ⟨3317, 3333, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_99 :
    ltS41_boxOk 10 ⟨3333, 3349, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_100 :
    ltS41_boxOk 10 ⟨3349, 3365, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_101 :
    ltS41_boxOk 10 ⟨3365, 3381, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_102 :
    ltS41_boxOk 10 ⟨3381, 3397, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_103 :
    ltS41_boxOk 10 ⟨3397, 3413, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_104 :
    ltS41_boxOk 10 ⟨3413, 3429, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_105 :
    ltS41_boxOk 10 ⟨3429, 3445, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_106 :
    ltS41_boxOk 10 ⟨3445, 3461, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_107 :
    ltS41_boxOk 10 ⟨3461, 3477, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_108 :
    ltS41_boxOk 10 ⟨3477, 3493, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_109 :
    ltS41_boxOk 10 ⟨3493, 3509, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_110 :
    ltS41_boxOk 10 ⟨3509, 3525, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_111 :
    ltS41_boxOk 10 ⟨3525, 3557, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_112 :
    ltS41_boxOk 10 ⟨3557, 3589, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_113 :
    ltS41_boxOk 10 ⟨3589, 3621, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_114 :
    ltS41_boxOk 10 ⟨3621, 3653, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_115 :
    ltS41_boxOk 10 ⟨3653, 3685, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_116 :
    ltS41_boxOk 10 ⟨3685, 3717, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_117 :
    ltS41_boxOk 10 ⟨3717, 3749, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_118 :
    ltS41_boxOk 10 ⟨3749, 3781, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_119 :
    ltS41_boxOk 10 ⟨3781, 3813, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_120 :
    ltS41_boxOk 10 ⟨3813, 3845, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_121 :
    ltS41_boxOk 10 ⟨3845, 3877, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_122 :
    ltS41_boxOk 10 ⟨3877, 3909, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_123 :
    ltS41_boxOk 10 ⟨3909, 3941, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_124 :
    ltS41_boxOk 10 ⟨3941, 3973, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_125 :
    ltS41_boxOk 10 ⟨3973, 4005, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_126 :
    ltS41_boxOk 10 ⟨4005, 4069, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_127 :
    ltS41_boxOk 10 ⟨4069, 4133, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_128 :
    ltS41_boxOk 10 ⟨4133, 4197, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_129 :
    ltS41_boxOk 10 ⟨4197, 4261, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_130 :
    ltS41_boxOk 10 ⟨4261, 4325, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_131 :
    ltS41_boxOk 10 ⟨4325, 4389, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_132 :
    ltS41_boxOk 10 ⟨4389, 4453, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_133 :
    ltS41_boxOk 10 ⟨4453, 4517, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_134 :
    ltS41_boxOk 10 ⟨4517, 4581, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_135 :
    ltS41_boxOk 10 ⟨4581, 4645, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_136 :
    ltS41_boxOk 10 ⟨4645, 4709, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_137 :
    ltS41_boxOk 10 ⟨4709, 4773, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_138 :
    ltS41_boxOk 10 ⟨4773, 4837, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_139 :
    ltS41_boxOk 10 ⟨4837, 4965, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_140 :
    ltS41_boxOk 10 ⟨4965, 5093, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_141 :
    ltS41_boxOk 10 ⟨5093, 5221, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_142 :
    ltS41_boxOk 10 ⟨5221, 5349, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_143 :
    ltS41_boxOk 10 ⟨5349, 5477, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_144 :
    ltS41_boxOk 10 ⟨5477, 5605, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_145 :
    ltS41_boxOk 10 ⟨5605, 5733, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_146 :
    ltS41_boxOk 10 ⟨5733, 5861, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_147 :
    ltS41_boxOk 10 ⟨5861, 5989, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_148 :
    ltS41_boxOk 10 ⟨5989, 6117, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_149 :
    ltS41_boxOk 10 ⟨6117, 6245, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_150 :
    ltS41_boxOk 10 ⟨6245, 6373, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_151 :
    ltS41_boxOk 10 ⟨6373, 6629, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_152 :
    ltS41_boxOk 10 ⟨6629, 6885, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_153 :
    ltS41_boxOk 10 ⟨6885, 7141, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_154 :
    ltS41_boxOk 10 ⟨7141, 7397, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_155 :
    ltS41_boxOk 10 ⟨7397, 7653, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_156 :
    ltS41_boxOk 10 ⟨7653, 7909, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_157 :
    ltS41_boxOk 10 ⟨7909, 8165, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_158 :
    ltS41_boxOk 10 ⟨8165, 8421, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_159 :
    ltS41_boxOk 10 ⟨8421, 8677, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_160 :
    ltS41_boxOk 10 ⟨8677, 8933, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_161 :
    ltS41_boxOk 10 ⟨8933, 9189, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_162 :
    ltS41_boxOk 10 ⟨9189, 9701, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_163 :
    ltS41_boxOk 10 ⟨9701, 10213, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_164 :
    ltS41_boxOk 10 ⟨10213, 10725, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_165 :
    ltS41_boxOk 10 ⟨10725, 11237, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_166 :
    ltS41_boxOk 10 ⟨11237, 11749, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_167 :
    ltS41_boxOk 10 ⟨11749, 12261, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_168 :
    ltS41_boxOk 10 ⟨12261, 12773, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_169 :
    ltS41_boxOk 10 ⟨12773, 13285, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_170 :
    ltS41_boxOk 10 ⟨13285, 13797, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_171 :
    ltS41_boxOk 10 ⟨13797, 14309, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_172 :
    ltS41_boxOk 10 ⟨14309, 14821, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_173 :
    ltS41_boxOk 10 ⟨14821, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      10 60 1
      3045 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      10 60 1
      11 1 (ltS41_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_59 <|
  hr
private theorem ltS41_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      10 60 1
      3813 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      10 60 1
      3045 256 (ltS41_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_119 <|
  hr
private theorem ltS41_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      10 60 1
      3813 256 ltS41_sp10_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp10_173 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS41_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      10 60 1
      11 1 ltS41_sp10_boxes = true :=
  ltS41_sp10_ok_s0 <|
  ltS41_sp10_ok_s1 <|
  ltS41_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
