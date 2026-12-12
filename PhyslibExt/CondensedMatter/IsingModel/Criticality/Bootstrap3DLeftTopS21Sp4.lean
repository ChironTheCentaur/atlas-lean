/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS21Core

/-!
# Single Spin Chunk 4 for `[0.5035, 0.5040] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS21` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS21_sp10_0 :
    ltS21_boxOk 10 ⟨2816, 2817, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_1 :
    ltS21_boxOk 10 ⟨2817, 2818, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_2 :
    ltS21_boxOk 10 ⟨2818, 2819, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_3 :
    ltS21_boxOk 10 ⟨2819, 2820, 256, 25, 9, 2⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_4 :
    ltS21_boxOk 10 ⟨5640, 5641, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_5 :
    ltS21_boxOk 10 ⟨5641, 5642, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_6 :
    ltS21_boxOk 10 ⟨5642, 5643, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_7 :
    ltS21_boxOk 10 ⟨5643, 5644, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_8 :
    ltS21_boxOk 10 ⟨5644, 5645, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_9 :
    ltS21_boxOk 10 ⟨5645, 5646, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_10 :
    ltS21_boxOk 10 ⟨5646, 5647, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_11 :
    ltS21_boxOk 10 ⟨5647, 5648, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_12 :
    ltS21_boxOk 10 ⟨5648, 5649, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_13 :
    ltS21_boxOk 10 ⟨5649, 5650, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_14 :
    ltS21_boxOk 10 ⟨2825, 2826, 256, 25, 8, 2⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_15 :
    ltS21_boxOk 10 ⟨2826, 2827, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_16 :
    ltS21_boxOk 10 ⟨2827, 2828, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_17 :
    ltS21_boxOk 10 ⟨2828, 2829, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_18 :
    ltS21_boxOk 10 ⟨2829, 2830, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_19 :
    ltS21_boxOk 10 ⟨2830, 2831, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_20 :
    ltS21_boxOk 10 ⟨2831, 2832, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_21 :
    ltS21_boxOk 10 ⟨2832, 2833, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_22 :
    ltS21_boxOk 10 ⟨2833, 2834, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_23 :
    ltS21_boxOk 10 ⟨2834, 2835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_24 :
    ltS21_boxOk 10 ⟨2835, 2836, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_25 :
    ltS21_boxOk 10 ⟨2836, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_26 :
    ltS21_boxOk 10 ⟨2837, 2838, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_27 :
    ltS21_boxOk 10 ⟨2838, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_28 :
    ltS21_boxOk 10 ⟨2839, 2840, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_29 :
    ltS21_boxOk 10 ⟨2840, 2841, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_30 :
    ltS21_boxOk 10 ⟨2841, 2842, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_31 :
    ltS21_boxOk 10 ⟨2842, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_32 :
    ltS21_boxOk 10 ⟨2843, 2844, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_33 :
    ltS21_boxOk 10 ⟨2844, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_34 :
    ltS21_boxOk 10 ⟨2845, 2846, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_35 :
    ltS21_boxOk 10 ⟨2846, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_36 :
    ltS21_boxOk 10 ⟨2847, 2849, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_37 :
    ltS21_boxOk 10 ⟨2849, 2851, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_38 :
    ltS21_boxOk 10 ⟨2851, 2853, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_39 :
    ltS21_boxOk 10 ⟨2853, 2855, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_40 :
    ltS21_boxOk 10 ⟨2855, 2857, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_41 :
    ltS21_boxOk 10 ⟨2857, 2859, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_42 :
    ltS21_boxOk 10 ⟨2859, 2861, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_43 :
    ltS21_boxOk 10 ⟨2861, 2863, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_44 :
    ltS21_boxOk 10 ⟨2863, 2865, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_45 :
    ltS21_boxOk 10 ⟨2865, 2867, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_46 :
    ltS21_boxOk 10 ⟨2867, 2869, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_47 :
    ltS21_boxOk 10 ⟨2869, 2871, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_48 :
    ltS21_boxOk 10 ⟨2871, 2873, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_49 :
    ltS21_boxOk 10 ⟨2873, 2875, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_50 :
    ltS21_boxOk 10 ⟨2875, 2877, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_51 :
    ltS21_boxOk 10 ⟨2877, 2879, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_52 :
    ltS21_boxOk 10 ⟨2879, 2881, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_53 :
    ltS21_boxOk 10 ⟨2881, 2883, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_54 :
    ltS21_boxOk 10 ⟨2883, 2885, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_55 :
    ltS21_boxOk 10 ⟨2885, 2887, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_56 :
    ltS21_boxOk 10 ⟨2887, 2889, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_57 :
    ltS21_boxOk 10 ⟨2889, 2891, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_58 :
    ltS21_boxOk 10 ⟨2891, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_59 :
    ltS21_boxOk 10 ⟨2893, 2895, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_60 :
    ltS21_boxOk 10 ⟨2895, 2897, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_61 :
    ltS21_boxOk 10 ⟨2897, 2899, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_62 :
    ltS21_boxOk 10 ⟨2899, 2901, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_63 :
    ltS21_boxOk 10 ⟨2901, 2903, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_64 :
    ltS21_boxOk 10 ⟨2903, 2905, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_65 :
    ltS21_boxOk 10 ⟨2905, 2907, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_66 :
    ltS21_boxOk 10 ⟨2907, 2909, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_67 :
    ltS21_boxOk 10 ⟨2909, 2911, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_68 :
    ltS21_boxOk 10 ⟨2911, 2915, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_69 :
    ltS21_boxOk 10 ⟨2915, 2919, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_70 :
    ltS21_boxOk 10 ⟨2919, 2923, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_71 :
    ltS21_boxOk 10 ⟨2923, 2927, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_72 :
    ltS21_boxOk 10 ⟨2927, 2931, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_73 :
    ltS21_boxOk 10 ⟨2931, 2935, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_74 :
    ltS21_boxOk 10 ⟨2935, 2939, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_75 :
    ltS21_boxOk 10 ⟨2939, 2943, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_76 :
    ltS21_boxOk 10 ⟨2943, 2947, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_77 :
    ltS21_boxOk 10 ⟨2947, 2951, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_78 :
    ltS21_boxOk 10 ⟨2951, 2955, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_79 :
    ltS21_boxOk 10 ⟨2955, 2959, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_80 :
    ltS21_boxOk 10 ⟨2959, 2963, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_81 :
    ltS21_boxOk 10 ⟨2963, 2967, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_82 :
    ltS21_boxOk 10 ⟨2967, 2971, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_83 :
    ltS21_boxOk 10 ⟨2971, 2975, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_84 :
    ltS21_boxOk 10 ⟨2975, 2979, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_85 :
    ltS21_boxOk 10 ⟨2979, 2983, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_86 :
    ltS21_boxOk 10 ⟨2983, 2987, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_87 :
    ltS21_boxOk 10 ⟨2987, 2991, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_88 :
    ltS21_boxOk 10 ⟨2991, 2995, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_89 :
    ltS21_boxOk 10 ⟨2995, 2999, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_90 :
    ltS21_boxOk 10 ⟨2999, 3003, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_91 :
    ltS21_boxOk 10 ⟨3003, 3007, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_92 :
    ltS21_boxOk 10 ⟨3007, 3011, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_93 :
    ltS21_boxOk 10 ⟨3011, 3015, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_94 :
    ltS21_boxOk 10 ⟨3015, 3019, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_95 :
    ltS21_boxOk 10 ⟨3019, 3023, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_96 :
    ltS21_boxOk 10 ⟨3023, 3027, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_97 :
    ltS21_boxOk 10 ⟨3027, 3031, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_98 :
    ltS21_boxOk 10 ⟨3031, 3035, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_99 :
    ltS21_boxOk 10 ⟨3035, 3039, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_100 :
    ltS21_boxOk 10 ⟨3039, 3043, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_101 :
    ltS21_boxOk 10 ⟨3043, 3047, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_102 :
    ltS21_boxOk 10 ⟨3047, 3051, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_103 :
    ltS21_boxOk 10 ⟨3051, 3055, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_104 :
    ltS21_boxOk 10 ⟨3055, 3059, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_105 :
    ltS21_boxOk 10 ⟨3059, 3063, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_106 :
    ltS21_boxOk 10 ⟨3063, 3067, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_107 :
    ltS21_boxOk 10 ⟨3067, 3071, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_108 :
    ltS21_boxOk 10 ⟨3071, 3075, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_109 :
    ltS21_boxOk 10 ⟨3075, 3079, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_110 :
    ltS21_boxOk 10 ⟨3079, 3083, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_111 :
    ltS21_boxOk 10 ⟨3083, 3087, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_112 :
    ltS21_boxOk 10 ⟨3087, 3091, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_113 :
    ltS21_boxOk 10 ⟨3091, 3095, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_114 :
    ltS21_boxOk 10 ⟨3095, 3099, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_115 :
    ltS21_boxOk 10 ⟨3099, 3103, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_116 :
    ltS21_boxOk 10 ⟨3103, 3107, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_117 :
    ltS21_boxOk 10 ⟨3107, 3111, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_118 :
    ltS21_boxOk 10 ⟨3111, 3115, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_119 :
    ltS21_boxOk 10 ⟨3115, 3119, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_120 :
    ltS21_boxOk 10 ⟨3119, 3123, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_121 :
    ltS21_boxOk 10 ⟨3123, 3127, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_122 :
    ltS21_boxOk 10 ⟨3127, 3131, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_123 :
    ltS21_boxOk 10 ⟨3131, 3135, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_124 :
    ltS21_boxOk 10 ⟨3135, 3139, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_125 :
    ltS21_boxOk 10 ⟨3139, 3143, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_126 :
    ltS21_boxOk 10 ⟨3143, 3147, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_127 :
    ltS21_boxOk 10 ⟨3147, 3151, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_128 :
    ltS21_boxOk 10 ⟨3151, 3155, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_129 :
    ltS21_boxOk 10 ⟨3155, 3159, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_130 :
    ltS21_boxOk 10 ⟨3159, 3163, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_131 :
    ltS21_boxOk 10 ⟨3163, 3167, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_132 :
    ltS21_boxOk 10 ⟨3167, 3171, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_133 :
    ltS21_boxOk 10 ⟨3171, 3175, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_134 :
    ltS21_boxOk 10 ⟨3175, 3179, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_135 :
    ltS21_boxOk 10 ⟨3179, 3183, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_136 :
    ltS21_boxOk 10 ⟨3183, 3187, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_137 :
    ltS21_boxOk 10 ⟨3187, 3191, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_138 :
    ltS21_boxOk 10 ⟨3191, 3195, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_139 :
    ltS21_boxOk 10 ⟨3195, 3199, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_140 :
    ltS21_boxOk 10 ⟨3199, 3203, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_141 :
    ltS21_boxOk 10 ⟨3203, 3207, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_142 :
    ltS21_boxOk 10 ⟨3207, 3211, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_143 :
    ltS21_boxOk 10 ⟨3211, 3215, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_144 :
    ltS21_boxOk 10 ⟨3215, 3219, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_145 :
    ltS21_boxOk 10 ⟨3219, 3223, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_146 :
    ltS21_boxOk 10 ⟨3223, 3227, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_147 :
    ltS21_boxOk 10 ⟨3227, 3231, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_148 :
    ltS21_boxOk 10 ⟨3231, 3235, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_149 :
    ltS21_boxOk 10 ⟨3235, 3239, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_150 :
    ltS21_boxOk 10 ⟨3239, 3247, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_151 :
    ltS21_boxOk 10 ⟨3247, 3255, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_152 :
    ltS21_boxOk 10 ⟨3255, 3263, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_153 :
    ltS21_boxOk 10 ⟨3263, 3271, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_154 :
    ltS21_boxOk 10 ⟨3271, 3279, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_155 :
    ltS21_boxOk 10 ⟨3279, 3287, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_156 :
    ltS21_boxOk 10 ⟨3287, 3295, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_157 :
    ltS21_boxOk 10 ⟨3295, 3303, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_158 :
    ltS21_boxOk 10 ⟨3303, 3311, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_159 :
    ltS21_boxOk 10 ⟨3311, 3319, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_160 :
    ltS21_boxOk 10 ⟨3319, 3327, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_161 :
    ltS21_boxOk 10 ⟨3327, 3335, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_162 :
    ltS21_boxOk 10 ⟨3335, 3343, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_163 :
    ltS21_boxOk 10 ⟨3343, 3351, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_164 :
    ltS21_boxOk 10 ⟨3351, 3359, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_165 :
    ltS21_boxOk 10 ⟨3359, 3367, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_166 :
    ltS21_boxOk 10 ⟨3367, 3375, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_167 :
    ltS21_boxOk 10 ⟨3375, 3383, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_168 :
    ltS21_boxOk 10 ⟨3383, 3391, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_169 :
    ltS21_boxOk 10 ⟨3391, 3399, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_170 :
    ltS21_boxOk 10 ⟨3399, 3407, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_171 :
    ltS21_boxOk 10 ⟨3407, 3415, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_172 :
    ltS21_boxOk 10 ⟨3415, 3423, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_173 :
    ltS21_boxOk 10 ⟨3423, 3431, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_174 :
    ltS21_boxOk 10 ⟨3431, 3439, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_175 :
    ltS21_boxOk 10 ⟨3439, 3447, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_176 :
    ltS21_boxOk 10 ⟨3447, 3455, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_177 :
    ltS21_boxOk 10 ⟨3455, 3463, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_178 :
    ltS21_boxOk 10 ⟨3463, 3471, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_179 :
    ltS21_boxOk 10 ⟨3471, 3479, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_180 :
    ltS21_boxOk 10 ⟨3479, 3487, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_181 :
    ltS21_boxOk 10 ⟨3487, 3495, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_182 :
    ltS21_boxOk 10 ⟨3495, 3503, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_183 :
    ltS21_boxOk 10 ⟨3503, 3511, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_184 :
    ltS21_boxOk 10 ⟨3511, 3519, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_185 :
    ltS21_boxOk 10 ⟨3519, 3527, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_186 :
    ltS21_boxOk 10 ⟨3527, 3535, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_187 :
    ltS21_boxOk 10 ⟨3535, 3543, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_188 :
    ltS21_boxOk 10 ⟨3543, 3551, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_189 :
    ltS21_boxOk 10 ⟨3551, 3567, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_190 :
    ltS21_boxOk 10 ⟨3567, 3583, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_191 :
    ltS21_boxOk 10 ⟨3583, 3599, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_192 :
    ltS21_boxOk 10 ⟨3599, 3615, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_193 :
    ltS21_boxOk 10 ⟨3615, 3631, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_194 :
    ltS21_boxOk 10 ⟨3631, 3647, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_195 :
    ltS21_boxOk 10 ⟨3647, 3663, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_196 :
    ltS21_boxOk 10 ⟨3663, 3679, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_197 :
    ltS21_boxOk 10 ⟨3679, 3695, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_198 :
    ltS21_boxOk 10 ⟨3695, 3711, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_199 :
    ltS21_boxOk 10 ⟨3711, 3727, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_200 :
    ltS21_boxOk 10 ⟨3727, 3743, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_201 :
    ltS21_boxOk 10 ⟨3743, 3759, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_202 :
    ltS21_boxOk 10 ⟨3759, 3775, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_203 :
    ltS21_boxOk 10 ⟨3775, 3791, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_204 :
    ltS21_boxOk 10 ⟨3791, 3807, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_205 :
    ltS21_boxOk 10 ⟨3807, 3823, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_206 :
    ltS21_boxOk 10 ⟨3823, 3839, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_207 :
    ltS21_boxOk 10 ⟨3839, 3855, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_208 :
    ltS21_boxOk 10 ⟨3855, 3871, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_209 :
    ltS21_boxOk 10 ⟨3871, 3887, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_210 :
    ltS21_boxOk 10 ⟨3887, 3903, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_211 :
    ltS21_boxOk 10 ⟨3903, 3919, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_212 :
    ltS21_boxOk 10 ⟨3919, 3935, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_213 :
    ltS21_boxOk 10 ⟨3935, 3951, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_214 :
    ltS21_boxOk 10 ⟨3951, 3967, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_215 :
    ltS21_boxOk 10 ⟨3967, 3983, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_216 :
    ltS21_boxOk 10 ⟨3983, 3999, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_217 :
    ltS21_boxOk 10 ⟨3999, 4015, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_218 :
    ltS21_boxOk 10 ⟨4015, 4031, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_219 :
    ltS21_boxOk 10 ⟨4031, 4047, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_220 :
    ltS21_boxOk 10 ⟨4047, 4063, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_221 :
    ltS21_boxOk 10 ⟨4063, 4079, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_222 :
    ltS21_boxOk 10 ⟨4079, 4111, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_223 :
    ltS21_boxOk 10 ⟨4111, 4143, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_224 :
    ltS21_boxOk 10 ⟨4143, 4175, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_225 :
    ltS21_boxOk 10 ⟨4175, 4207, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_226 :
    ltS21_boxOk 10 ⟨4207, 4239, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_227 :
    ltS21_boxOk 10 ⟨4239, 4271, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_228 :
    ltS21_boxOk 10 ⟨4271, 4303, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_229 :
    ltS21_boxOk 10 ⟨4303, 4335, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_230 :
    ltS21_boxOk 10 ⟨4335, 4367, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_231 :
    ltS21_boxOk 10 ⟨4367, 4399, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_232 :
    ltS21_boxOk 10 ⟨4399, 4431, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_233 :
    ltS21_boxOk 10 ⟨4431, 4463, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_234 :
    ltS21_boxOk 10 ⟨4463, 4495, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_235 :
    ltS21_boxOk 10 ⟨4495, 4527, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_236 :
    ltS21_boxOk 10 ⟨4527, 4559, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_237 :
    ltS21_boxOk 10 ⟨4559, 4591, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_238 :
    ltS21_boxOk 10 ⟨4591, 4623, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_239 :
    ltS21_boxOk 10 ⟨4623, 4655, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_240 :
    ltS21_boxOk 10 ⟨4655, 4687, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_241 :
    ltS21_boxOk 10 ⟨4687, 4719, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_242 :
    ltS21_boxOk 10 ⟨4719, 4751, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_243 :
    ltS21_boxOk 10 ⟨4751, 4783, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_244 :
    ltS21_boxOk 10 ⟨4783, 4815, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_245 :
    ltS21_boxOk 10 ⟨4815, 4847, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_246 :
    ltS21_boxOk 10 ⟨4847, 4879, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_247 :
    ltS21_boxOk 10 ⟨4879, 4911, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_248 :
    ltS21_boxOk 10 ⟨4911, 4943, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_249 :
    ltS21_boxOk 10 ⟨4943, 4975, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_250 :
    ltS21_boxOk 10 ⟨4975, 5039, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_251 :
    ltS21_boxOk 10 ⟨5039, 5103, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_252 :
    ltS21_boxOk 10 ⟨5103, 5167, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_253 :
    ltS21_boxOk 10 ⟨5167, 5231, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_254 :
    ltS21_boxOk 10 ⟨5231, 5295, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_255 :
    ltS21_boxOk 10 ⟨5295, 5359, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_256 :
    ltS21_boxOk 10 ⟨5359, 5423, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_257 :
    ltS21_boxOk 10 ⟨5423, 5487, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_258 :
    ltS21_boxOk 10 ⟨5487, 5551, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_259 :
    ltS21_boxOk 10 ⟨5551, 5615, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_260 :
    ltS21_boxOk 10 ⟨5615, 5679, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_261 :
    ltS21_boxOk 10 ⟨5679, 5743, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_262 :
    ltS21_boxOk 10 ⟨5743, 5807, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_263 :
    ltS21_boxOk 10 ⟨5807, 5871, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_264 :
    ltS21_boxOk 10 ⟨5871, 5935, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_265 :
    ltS21_boxOk 10 ⟨5935, 5999, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_266 :
    ltS21_boxOk 10 ⟨5999, 6063, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_267 :
    ltS21_boxOk 10 ⟨6063, 6127, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_268 :
    ltS21_boxOk 10 ⟨6127, 6191, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_269 :
    ltS21_boxOk 10 ⟨6191, 6255, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_270 :
    ltS21_boxOk 10 ⟨6255, 6319, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_271 :
    ltS21_boxOk 10 ⟨6319, 6383, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_272 :
    ltS21_boxOk 10 ⟨6383, 6447, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_273 :
    ltS21_boxOk 10 ⟨6447, 6575, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_274 :
    ltS21_boxOk 10 ⟨6575, 6703, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_275 :
    ltS21_boxOk 10 ⟨6703, 6831, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_276 :
    ltS21_boxOk 10 ⟨6831, 6959, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_277 :
    ltS21_boxOk 10 ⟨6959, 7087, 256, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_278 :
    ltS21_boxOk 10 ⟨7087, 7215, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_279 :
    ltS21_boxOk 10 ⟨7215, 7343, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_280 :
    ltS21_boxOk 10 ⟨7343, 7471, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_281 :
    ltS21_boxOk 10 ⟨7471, 7599, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_282 :
    ltS21_boxOk 10 ⟨7599, 7727, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_283 :
    ltS21_boxOk 10 ⟨7727, 7855, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_284 :
    ltS21_boxOk 10 ⟨7855, 7983, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_285 :
    ltS21_boxOk 10 ⟨7983, 8111, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_286 :
    ltS21_boxOk 10 ⟨8111, 8239, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_287 :
    ltS21_boxOk 10 ⟨8239, 8367, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_288 :
    ltS21_boxOk 10 ⟨8367, 8495, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_289 :
    ltS21_boxOk 10 ⟨8495, 8623, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_290 :
    ltS21_boxOk 10 ⟨8623, 8751, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_291 :
    ltS21_boxOk 10 ⟨8751, 8879, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_292 :
    ltS21_boxOk 10 ⟨8879, 9007, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_293 :
    ltS21_boxOk 10 ⟨9007, 9135, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_294 :
    ltS21_boxOk 10 ⟨9135, 9391, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_295 :
    ltS21_boxOk 10 ⟨9391, 9647, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_296 :
    ltS21_boxOk 10 ⟨9647, 9903, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_297 :
    ltS21_boxOk 10 ⟨9903, 10159, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_298 :
    ltS21_boxOk 10 ⟨10159, 10415, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_299 :
    ltS21_boxOk 10 ⟨10415, 10671, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_300 :
    ltS21_boxOk 10 ⟨10671, 10927, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_301 :
    ltS21_boxOk 10 ⟨10927, 11183, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_302 :
    ltS21_boxOk 10 ⟨11183, 11439, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_303 :
    ltS21_boxOk 10 ⟨11439, 11695, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_304 :
    ltS21_boxOk 10 ⟨11695, 11951, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_305 :
    ltS21_boxOk 10 ⟨11951, 12207, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_306 :
    ltS21_boxOk 10 ⟨12207, 12463, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_307 :
    ltS21_boxOk 10 ⟨12463, 12719, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_308 :
    ltS21_boxOk 10 ⟨12719, 12975, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_309 :
    ltS21_boxOk 10 ⟨12975, 13231, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_310 :
    ltS21_boxOk 10 ⟨13231, 13487, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_311 :
    ltS21_boxOk 10 ⟨13487, 13743, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_312 :
    ltS21_boxOk 10 ⟨13743, 13999, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_313 :
    ltS21_boxOk 10 ⟨13999, 14255, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_314 :
    ltS21_boxOk 10 ⟨14255, 14767, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_315 :
    ltS21_boxOk 10 ⟨29534, 30127, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_316 :
    ltS21_boxOk 10 ⟨30127, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      2895 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      11 1 (ltS21_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_59 <|
  hr
private theorem ltS21_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      3119 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      2895 256 (ltS21_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_119 <|
  hr
private theorem ltS21_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      3479 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      3119 256 (ltS21_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_179 <|
  hr
private theorem ltS21_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      4655 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      3479 256 (ltS21_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_239 <|
  hr
private theorem ltS21_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      10671 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      4655 256 (ltS21_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_299 <|
  hr
private theorem ltS21_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      10671 256 ltS21_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp10_316 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS21_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      10 60 1
      11 1 ltS21_sp10_boxes = true :=
  ltS21_sp10_ok_s0 <|
  ltS21_sp10_ok_s1 <|
  ltS21_sp10_ok_s2 <|
  ltS21_sp10_ok_s3 <|
  ltS21_sp10_ok_s4 <|
  ltS21_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
