/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS51Core

/-!
# Single Spin Chunk 4 for `[0.5125, 0.5130] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS51` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS51_sp10_0 :
    ltS51_boxOk 10 ⟨2816, 2817, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_1 :
    ltS51_boxOk 10 ⟨2817, 2818, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_2 :
    ltS51_boxOk 10 ⟨2818, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_3 :
    ltS51_boxOk 10 ⟨2819, 2821, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_4 :
    ltS51_boxOk 10 ⟨2821, 2823, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_5 :
    ltS51_boxOk 10 ⟨2823, 2825, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_6 :
    ltS51_boxOk 10 ⟨2825, 2827, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_7 :
    ltS51_boxOk 10 ⟨2827, 2829, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_8 :
    ltS51_boxOk 10 ⟨2829, 2831, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_9 :
    ltS51_boxOk 10 ⟨2831, 2833, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_10 :
    ltS51_boxOk 10 ⟨2833, 2835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_11 :
    ltS51_boxOk 10 ⟨2835, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_12 :
    ltS51_boxOk 10 ⟨2837, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_13 :
    ltS51_boxOk 10 ⟨2839, 2841, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_14 :
    ltS51_boxOk 10 ⟨2841, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_15 :
    ltS51_boxOk 10 ⟨2843, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_16 :
    ltS51_boxOk 10 ⟨2845, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_17 :
    ltS51_boxOk 10 ⟨2847, 2849, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_18 :
    ltS51_boxOk 10 ⟨2849, 2851, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_19 :
    ltS51_boxOk 10 ⟨2851, 2853, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_20 :
    ltS51_boxOk 10 ⟨2853, 2855, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_21 :
    ltS51_boxOk 10 ⟨2855, 2857, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_22 :
    ltS51_boxOk 10 ⟨2857, 2859, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_23 :
    ltS51_boxOk 10 ⟨2859, 2861, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_24 :
    ltS51_boxOk 10 ⟨2861, 2863, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_25 :
    ltS51_boxOk 10 ⟨2863, 2865, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_26 :
    ltS51_boxOk 10 ⟨2865, 2867, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_27 :
    ltS51_boxOk 10 ⟨2867, 2869, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_28 :
    ltS51_boxOk 10 ⟨2869, 2871, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_29 :
    ltS51_boxOk 10 ⟨2871, 2873, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_30 :
    ltS51_boxOk 10 ⟨2873, 2875, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_31 :
    ltS51_boxOk 10 ⟨2875, 2877, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_32 :
    ltS51_boxOk 10 ⟨2877, 2879, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_33 :
    ltS51_boxOk 10 ⟨2879, 2881, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_34 :
    ltS51_boxOk 10 ⟨2881, 2883, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_35 :
    ltS51_boxOk 10 ⟨2883, 2885, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_36 :
    ltS51_boxOk 10 ⟨2885, 2887, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_37 :
    ltS51_boxOk 10 ⟨2887, 2889, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_38 :
    ltS51_boxOk 10 ⟨2889, 2891, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_39 :
    ltS51_boxOk 10 ⟨2891, 2893, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_40 :
    ltS51_boxOk 10 ⟨2893, 2895, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_41 :
    ltS51_boxOk 10 ⟨2895, 2897, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_42 :
    ltS51_boxOk 10 ⟨2897, 2899, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_43 :
    ltS51_boxOk 10 ⟨2899, 2901, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_44 :
    ltS51_boxOk 10 ⟨2901, 2903, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_45 :
    ltS51_boxOk 10 ⟨2903, 2905, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_46 :
    ltS51_boxOk 10 ⟨2905, 2907, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_47 :
    ltS51_boxOk 10 ⟨2907, 2909, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_48 :
    ltS51_boxOk 10 ⟨2909, 2911, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_49 :
    ltS51_boxOk 10 ⟨2911, 2913, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_50 :
    ltS51_boxOk 10 ⟨2913, 2915, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_51 :
    ltS51_boxOk 10 ⟨2915, 2917, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_52 :
    ltS51_boxOk 10 ⟨2917, 2919, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_53 :
    ltS51_boxOk 10 ⟨2919, 2921, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_54 :
    ltS51_boxOk 10 ⟨2921, 2923, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_55 :
    ltS51_boxOk 10 ⟨2923, 2927, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_56 :
    ltS51_boxOk 10 ⟨2927, 2931, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_57 :
    ltS51_boxOk 10 ⟨2931, 2935, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_58 :
    ltS51_boxOk 10 ⟨2935, 2939, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_59 :
    ltS51_boxOk 10 ⟨2939, 2943, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_60 :
    ltS51_boxOk 10 ⟨2943, 2947, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_61 :
    ltS51_boxOk 10 ⟨2947, 2951, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_62 :
    ltS51_boxOk 10 ⟨2951, 2955, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_63 :
    ltS51_boxOk 10 ⟨2955, 2959, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_64 :
    ltS51_boxOk 10 ⟨2959, 2963, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_65 :
    ltS51_boxOk 10 ⟨2963, 2967, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_66 :
    ltS51_boxOk 10 ⟨2967, 2971, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_67 :
    ltS51_boxOk 10 ⟨2971, 2975, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_68 :
    ltS51_boxOk 10 ⟨2975, 2979, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_69 :
    ltS51_boxOk 10 ⟨2979, 2983, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_70 :
    ltS51_boxOk 10 ⟨2983, 2987, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_71 :
    ltS51_boxOk 10 ⟨2987, 2991, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_72 :
    ltS51_boxOk 10 ⟨2991, 2995, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_73 :
    ltS51_boxOk 10 ⟨2995, 2999, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_74 :
    ltS51_boxOk 10 ⟨2999, 3003, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_75 :
    ltS51_boxOk 10 ⟨3003, 3007, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_76 :
    ltS51_boxOk 10 ⟨3007, 3011, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_77 :
    ltS51_boxOk 10 ⟨3011, 3015, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_78 :
    ltS51_boxOk 10 ⟨3015, 3019, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_79 :
    ltS51_boxOk 10 ⟨3019, 3023, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_80 :
    ltS51_boxOk 10 ⟨3023, 3027, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_81 :
    ltS51_boxOk 10 ⟨3027, 3031, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_82 :
    ltS51_boxOk 10 ⟨3031, 3035, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_83 :
    ltS51_boxOk 10 ⟨3035, 3039, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_84 :
    ltS51_boxOk 10 ⟨3039, 3043, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_85 :
    ltS51_boxOk 10 ⟨3043, 3047, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_86 :
    ltS51_boxOk 10 ⟨3047, 3051, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_87 :
    ltS51_boxOk 10 ⟨3051, 3055, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_88 :
    ltS51_boxOk 10 ⟨3055, 3059, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_89 :
    ltS51_boxOk 10 ⟨3059, 3063, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_90 :
    ltS51_boxOk 10 ⟨3063, 3067, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_91 :
    ltS51_boxOk 10 ⟨3067, 3071, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_92 :
    ltS51_boxOk 10 ⟨3071, 3075, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_93 :
    ltS51_boxOk 10 ⟨3075, 3079, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_94 :
    ltS51_boxOk 10 ⟨3079, 3083, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_95 :
    ltS51_boxOk 10 ⟨3083, 3087, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_96 :
    ltS51_boxOk 10 ⟨3087, 3091, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_97 :
    ltS51_boxOk 10 ⟨3091, 3095, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_98 :
    ltS51_boxOk 10 ⟨3095, 3099, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_99 :
    ltS51_boxOk 10 ⟨3099, 3103, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_100 :
    ltS51_boxOk 10 ⟨3103, 3107, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_101 :
    ltS51_boxOk 10 ⟨3107, 3111, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_102 :
    ltS51_boxOk 10 ⟨3111, 3119, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_103 :
    ltS51_boxOk 10 ⟨3119, 3127, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_104 :
    ltS51_boxOk 10 ⟨3127, 3135, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_105 :
    ltS51_boxOk 10 ⟨3135, 3143, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_106 :
    ltS51_boxOk 10 ⟨3143, 3151, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_107 :
    ltS51_boxOk 10 ⟨3151, 3159, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_108 :
    ltS51_boxOk 10 ⟨3159, 3167, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_109 :
    ltS51_boxOk 10 ⟨3167, 3175, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_110 :
    ltS51_boxOk 10 ⟨3175, 3183, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_111 :
    ltS51_boxOk 10 ⟨3183, 3191, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_112 :
    ltS51_boxOk 10 ⟨3191, 3199, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_113 :
    ltS51_boxOk 10 ⟨3199, 3207, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_114 :
    ltS51_boxOk 10 ⟨3207, 3215, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_115 :
    ltS51_boxOk 10 ⟨3215, 3223, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_116 :
    ltS51_boxOk 10 ⟨3223, 3231, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_117 :
    ltS51_boxOk 10 ⟨3231, 3239, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_118 :
    ltS51_boxOk 10 ⟨3239, 3247, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_119 :
    ltS51_boxOk 10 ⟨3247, 3255, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_120 :
    ltS51_boxOk 10 ⟨3255, 3263, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_121 :
    ltS51_boxOk 10 ⟨3263, 3271, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_122 :
    ltS51_boxOk 10 ⟨3271, 3287, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_123 :
    ltS51_boxOk 10 ⟨3287, 3303, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_124 :
    ltS51_boxOk 10 ⟨3303, 3319, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_125 :
    ltS51_boxOk 10 ⟨3319, 3335, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_126 :
    ltS51_boxOk 10 ⟨3335, 3351, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_127 :
    ltS51_boxOk 10 ⟨3351, 3367, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_128 :
    ltS51_boxOk 10 ⟨3367, 3383, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_129 :
    ltS51_boxOk 10 ⟨3383, 3399, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_130 :
    ltS51_boxOk 10 ⟨3399, 3415, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_131 :
    ltS51_boxOk 10 ⟨3415, 3431, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_132 :
    ltS51_boxOk 10 ⟨3431, 3447, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_133 :
    ltS51_boxOk 10 ⟨3447, 3463, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_134 :
    ltS51_boxOk 10 ⟨3463, 3479, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_135 :
    ltS51_boxOk 10 ⟨3479, 3495, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_136 :
    ltS51_boxOk 10 ⟨3495, 3511, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_137 :
    ltS51_boxOk 10 ⟨3511, 3527, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_138 :
    ltS51_boxOk 10 ⟨3527, 3559, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_139 :
    ltS51_boxOk 10 ⟨3559, 3591, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_140 :
    ltS51_boxOk 10 ⟨3591, 3623, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_141 :
    ltS51_boxOk 10 ⟨3623, 3655, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_142 :
    ltS51_boxOk 10 ⟨3655, 3687, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_143 :
    ltS51_boxOk 10 ⟨3687, 3719, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_144 :
    ltS51_boxOk 10 ⟨3719, 3751, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_145 :
    ltS51_boxOk 10 ⟨3751, 3783, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_146 :
    ltS51_boxOk 10 ⟨3783, 3815, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_147 :
    ltS51_boxOk 10 ⟨3815, 3847, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_148 :
    ltS51_boxOk 10 ⟨3847, 3879, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_149 :
    ltS51_boxOk 10 ⟨3879, 3911, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_150 :
    ltS51_boxOk 10 ⟨3911, 3943, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_151 :
    ltS51_boxOk 10 ⟨3943, 3975, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_152 :
    ltS51_boxOk 10 ⟨3975, 4039, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_153 :
    ltS51_boxOk 10 ⟨4039, 4103, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_154 :
    ltS51_boxOk 10 ⟨4103, 4167, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_155 :
    ltS51_boxOk 10 ⟨4167, 4231, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_156 :
    ltS51_boxOk 10 ⟨4231, 4295, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_157 :
    ltS51_boxOk 10 ⟨4295, 4359, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_158 :
    ltS51_boxOk 10 ⟨4359, 4423, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_159 :
    ltS51_boxOk 10 ⟨4423, 4487, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_160 :
    ltS51_boxOk 10 ⟨4487, 4551, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_161 :
    ltS51_boxOk 10 ⟨4551, 4615, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_162 :
    ltS51_boxOk 10 ⟨4615, 4679, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_163 :
    ltS51_boxOk 10 ⟨4679, 4743, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_164 :
    ltS51_boxOk 10 ⟨4743, 4807, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_165 :
    ltS51_boxOk 10 ⟨4807, 4935, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_166 :
    ltS51_boxOk 10 ⟨4935, 5063, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_167 :
    ltS51_boxOk 10 ⟨5063, 5191, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_168 :
    ltS51_boxOk 10 ⟨5191, 5319, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_169 :
    ltS51_boxOk 10 ⟨5319, 5447, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_170 :
    ltS51_boxOk 10 ⟨5447, 5575, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_171 :
    ltS51_boxOk 10 ⟨5575, 5703, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_172 :
    ltS51_boxOk 10 ⟨5703, 5831, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_173 :
    ltS51_boxOk 10 ⟨5831, 5959, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_174 :
    ltS51_boxOk 10 ⟨5959, 6087, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_175 :
    ltS51_boxOk 10 ⟨6087, 6215, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_176 :
    ltS51_boxOk 10 ⟨6215, 6471, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_177 :
    ltS51_boxOk 10 ⟨6471, 6727, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_178 :
    ltS51_boxOk 10 ⟨6727, 6983, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_179 :
    ltS51_boxOk 10 ⟨6983, 7239, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_180 :
    ltS51_boxOk 10 ⟨7239, 7495, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_181 :
    ltS51_boxOk 10 ⟨7495, 7751, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_182 :
    ltS51_boxOk 10 ⟨7751, 8007, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_183 :
    ltS51_boxOk 10 ⟨8007, 8263, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_184 :
    ltS51_boxOk 10 ⟨8263, 8519, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_185 :
    ltS51_boxOk 10 ⟨8519, 8775, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_186 :
    ltS51_boxOk 10 ⟨8775, 9031, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_187 :
    ltS51_boxOk 10 ⟨9031, 9543, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_188 :
    ltS51_boxOk 10 ⟨9543, 10055, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_189 :
    ltS51_boxOk 10 ⟨10055, 10567, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_190 :
    ltS51_boxOk 10 ⟨10567, 11079, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_191 :
    ltS51_boxOk 10 ⟨11079, 11591, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_192 :
    ltS51_boxOk 10 ⟨11591, 12103, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_193 :
    ltS51_boxOk 10 ⟨12103, 12615, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_194 :
    ltS51_boxOk 10 ⟨12615, 13127, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_195 :
    ltS51_boxOk 10 ⟨13127, 13639, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_196 :
    ltS51_boxOk 10 ⟨13639, 14151, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_197 :
    ltS51_boxOk 10 ⟨14151, 14663, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_198 :
    ltS51_boxOk 10 ⟨14663, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      10 60 1
      2943 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      10 60 1
      11 1 (ltS51_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_59 <|
  hr
private theorem ltS51_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      10 60 1
      3255 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      10 60 1
      2943 256 (ltS51_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_119 <|
  hr
private theorem ltS51_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      10 60 1
      7239 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      10 60 1
      3255 256 (ltS51_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_179 <|
  hr
private theorem ltS51_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      10 60 1
      7239 256 ltS51_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp10_198 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS51_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      10 60 1
      11 1 ltS51_sp10_boxes = true :=
  ltS51_sp10_ok_s0 <|
  ltS51_sp10_ok_s1 <|
  ltS51_sp10_ok_s2 <|
  ltS51_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
