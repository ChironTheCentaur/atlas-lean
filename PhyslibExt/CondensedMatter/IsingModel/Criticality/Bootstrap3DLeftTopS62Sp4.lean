/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS62Core

/-!
# Single Spin Chunk 4 for `[0.51560, 0.51590] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS62` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS62_sp10_0 :
    ltS62_boxOk 10 ⟨1408, 1409, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_1 :
    ltS62_boxOk 10 ⟨2818, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_2 :
    ltS62_boxOk 10 ⟨2819, 2820, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_3 :
    ltS62_boxOk 10 ⟨2820, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_4 :
    ltS62_boxOk 10 ⟨2821, 2822, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_5 :
    ltS62_boxOk 10 ⟨2822, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_6 :
    ltS62_boxOk 10 ⟨2823, 2824, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_7 :
    ltS62_boxOk 10 ⟨2824, 2825, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_8 :
    ltS62_boxOk 10 ⟨2825, 2826, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_9 :
    ltS62_boxOk 10 ⟨2826, 2827, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_10 :
    ltS62_boxOk 10 ⟨2827, 2828, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_11 :
    ltS62_boxOk 10 ⟨2828, 2829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_12 :
    ltS62_boxOk 10 ⟨2829, 2830, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_13 :
    ltS62_boxOk 10 ⟨2830, 2831, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_14 :
    ltS62_boxOk 10 ⟨2831, 2832, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_15 :
    ltS62_boxOk 10 ⟨2832, 2833, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_16 :
    ltS62_boxOk 10 ⟨2833, 2834, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_17 :
    ltS62_boxOk 10 ⟨2834, 2835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_18 :
    ltS62_boxOk 10 ⟨2835, 2836, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_19 :
    ltS62_boxOk 10 ⟨2836, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_20 :
    ltS62_boxOk 10 ⟨2837, 2838, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_21 :
    ltS62_boxOk 10 ⟨2838, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_22 :
    ltS62_boxOk 10 ⟨2839, 2840, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_23 :
    ltS62_boxOk 10 ⟨2840, 2841, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_24 :
    ltS62_boxOk 10 ⟨2841, 2842, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_25 :
    ltS62_boxOk 10 ⟨2842, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_26 :
    ltS62_boxOk 10 ⟨2843, 2844, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_27 :
    ltS62_boxOk 10 ⟨2844, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_28 :
    ltS62_boxOk 10 ⟨2845, 2846, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_29 :
    ltS62_boxOk 10 ⟨2846, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_30 :
    ltS62_boxOk 10 ⟨2847, 2849, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_31 :
    ltS62_boxOk 10 ⟨2849, 2851, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_32 :
    ltS62_boxOk 10 ⟨2851, 2853, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_33 :
    ltS62_boxOk 10 ⟨2853, 2855, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_34 :
    ltS62_boxOk 10 ⟨2855, 2857, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_35 :
    ltS62_boxOk 10 ⟨2857, 2859, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_36 :
    ltS62_boxOk 10 ⟨2859, 2861, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_37 :
    ltS62_boxOk 10 ⟨2861, 2863, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_38 :
    ltS62_boxOk 10 ⟨2863, 2865, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_39 :
    ltS62_boxOk 10 ⟨2865, 2867, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_40 :
    ltS62_boxOk 10 ⟨2867, 2869, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_41 :
    ltS62_boxOk 10 ⟨2869, 2871, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_42 :
    ltS62_boxOk 10 ⟨2871, 2873, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_43 :
    ltS62_boxOk 10 ⟨2873, 2875, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_44 :
    ltS62_boxOk 10 ⟨2875, 2877, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_45 :
    ltS62_boxOk 10 ⟨2877, 2879, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_46 :
    ltS62_boxOk 10 ⟨2879, 2881, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_47 :
    ltS62_boxOk 10 ⟨2881, 2883, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_48 :
    ltS62_boxOk 10 ⟨2883, 2885, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_49 :
    ltS62_boxOk 10 ⟨2885, 2887, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_50 :
    ltS62_boxOk 10 ⟨2887, 2889, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_51 :
    ltS62_boxOk 10 ⟨2889, 2891, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_52 :
    ltS62_boxOk 10 ⟨2891, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_53 :
    ltS62_boxOk 10 ⟨2893, 2895, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_54 :
    ltS62_boxOk 10 ⟨2895, 2897, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_55 :
    ltS62_boxOk 10 ⟨2897, 2899, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_56 :
    ltS62_boxOk 10 ⟨2899, 2903, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_57 :
    ltS62_boxOk 10 ⟨2903, 2907, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_58 :
    ltS62_boxOk 10 ⟨2907, 2911, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_59 :
    ltS62_boxOk 10 ⟨2911, 2915, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_60 :
    ltS62_boxOk 10 ⟨2915, 2919, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_61 :
    ltS62_boxOk 10 ⟨2919, 2923, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_62 :
    ltS62_boxOk 10 ⟨2923, 2927, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_63 :
    ltS62_boxOk 10 ⟨2927, 2931, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_64 :
    ltS62_boxOk 10 ⟨2931, 2935, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_65 :
    ltS62_boxOk 10 ⟨2935, 2939, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_66 :
    ltS62_boxOk 10 ⟨2939, 2943, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_67 :
    ltS62_boxOk 10 ⟨2943, 2947, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_68 :
    ltS62_boxOk 10 ⟨2947, 2951, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_69 :
    ltS62_boxOk 10 ⟨2951, 2955, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_70 :
    ltS62_boxOk 10 ⟨2955, 2959, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_71 :
    ltS62_boxOk 10 ⟨2959, 2963, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_72 :
    ltS62_boxOk 10 ⟨2963, 2967, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_73 :
    ltS62_boxOk 10 ⟨2967, 2971, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_74 :
    ltS62_boxOk 10 ⟨2971, 2975, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_75 :
    ltS62_boxOk 10 ⟨2975, 2979, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_76 :
    ltS62_boxOk 10 ⟨2979, 2983, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_77 :
    ltS62_boxOk 10 ⟨2983, 2987, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_78 :
    ltS62_boxOk 10 ⟨2987, 2991, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_79 :
    ltS62_boxOk 10 ⟨2991, 2995, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_80 :
    ltS62_boxOk 10 ⟨2995, 2999, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_81 :
    ltS62_boxOk 10 ⟨2999, 3003, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_82 :
    ltS62_boxOk 10 ⟨3003, 3007, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_83 :
    ltS62_boxOk 10 ⟨3007, 3011, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_84 :
    ltS62_boxOk 10 ⟨3011, 3015, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_85 :
    ltS62_boxOk 10 ⟨3015, 3019, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_86 :
    ltS62_boxOk 10 ⟨3019, 3023, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_87 :
    ltS62_boxOk 10 ⟨3023, 3027, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_88 :
    ltS62_boxOk 10 ⟨3027, 3031, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_89 :
    ltS62_boxOk 10 ⟨3031, 3035, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_90 :
    ltS62_boxOk 10 ⟨3035, 3039, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_91 :
    ltS62_boxOk 10 ⟨3039, 3043, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_92 :
    ltS62_boxOk 10 ⟨3043, 3047, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_93 :
    ltS62_boxOk 10 ⟨3047, 3051, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_94 :
    ltS62_boxOk 10 ⟨3051, 3055, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_95 :
    ltS62_boxOk 10 ⟨3055, 3059, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_96 :
    ltS62_boxOk 10 ⟨3059, 3063, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_97 :
    ltS62_boxOk 10 ⟨3063, 3067, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_98 :
    ltS62_boxOk 10 ⟨3067, 3071, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_99 :
    ltS62_boxOk 10 ⟨3071, 3075, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_100 :
    ltS62_boxOk 10 ⟨3075, 3079, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_101 :
    ltS62_boxOk 10 ⟨3079, 3083, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_102 :
    ltS62_boxOk 10 ⟨3083, 3087, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_103 :
    ltS62_boxOk 10 ⟨3087, 3091, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_104 :
    ltS62_boxOk 10 ⟨3091, 3095, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_105 :
    ltS62_boxOk 10 ⟨3095, 3099, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_106 :
    ltS62_boxOk 10 ⟨3099, 3103, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_107 :
    ltS62_boxOk 10 ⟨3103, 3107, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_108 :
    ltS62_boxOk 10 ⟨3107, 3111, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_109 :
    ltS62_boxOk 10 ⟨3111, 3115, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_110 :
    ltS62_boxOk 10 ⟨3115, 3119, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_111 :
    ltS62_boxOk 10 ⟨3119, 3123, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_112 :
    ltS62_boxOk 10 ⟨3123, 3127, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_113 :
    ltS62_boxOk 10 ⟨3127, 3131, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_114 :
    ltS62_boxOk 10 ⟨3131, 3135, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_115 :
    ltS62_boxOk 10 ⟨3135, 3139, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_116 :
    ltS62_boxOk 10 ⟨3139, 3143, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_117 :
    ltS62_boxOk 10 ⟨3143, 3147, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_118 :
    ltS62_boxOk 10 ⟨3147, 3151, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_119 :
    ltS62_boxOk 10 ⟨3151, 3155, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_120 :
    ltS62_boxOk 10 ⟨3155, 3159, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_121 :
    ltS62_boxOk 10 ⟨3159, 3163, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_122 :
    ltS62_boxOk 10 ⟨3163, 3167, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_123 :
    ltS62_boxOk 10 ⟨3167, 3171, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_124 :
    ltS62_boxOk 10 ⟨3171, 3179, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_125 :
    ltS62_boxOk 10 ⟨3179, 3187, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_126 :
    ltS62_boxOk 10 ⟨3187, 3195, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_127 :
    ltS62_boxOk 10 ⟨3195, 3203, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_128 :
    ltS62_boxOk 10 ⟨3203, 3211, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_129 :
    ltS62_boxOk 10 ⟨3211, 3219, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_130 :
    ltS62_boxOk 10 ⟨3219, 3227, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_131 :
    ltS62_boxOk 10 ⟨3227, 3235, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_132 :
    ltS62_boxOk 10 ⟨3235, 3243, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_133 :
    ltS62_boxOk 10 ⟨3243, 3251, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_134 :
    ltS62_boxOk 10 ⟨3251, 3259, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_135 :
    ltS62_boxOk 10 ⟨3259, 3267, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_136 :
    ltS62_boxOk 10 ⟨3267, 3275, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_137 :
    ltS62_boxOk 10 ⟨3275, 3283, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_138 :
    ltS62_boxOk 10 ⟨3283, 3291, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_139 :
    ltS62_boxOk 10 ⟨3291, 3299, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_140 :
    ltS62_boxOk 10 ⟨3299, 3307, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_141 :
    ltS62_boxOk 10 ⟨3307, 3315, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_142 :
    ltS62_boxOk 10 ⟨3315, 3323, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_143 :
    ltS62_boxOk 10 ⟨3323, 3331, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_144 :
    ltS62_boxOk 10 ⟨3331, 3347, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_145 :
    ltS62_boxOk 10 ⟨3347, 3363, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_146 :
    ltS62_boxOk 10 ⟨3363, 3379, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_147 :
    ltS62_boxOk 10 ⟨3379, 3395, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_148 :
    ltS62_boxOk 10 ⟨3395, 3411, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_149 :
    ltS62_boxOk 10 ⟨3411, 3427, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_150 :
    ltS62_boxOk 10 ⟨3427, 3443, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_151 :
    ltS62_boxOk 10 ⟨3443, 3459, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_152 :
    ltS62_boxOk 10 ⟨3459, 3475, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_153 :
    ltS62_boxOk 10 ⟨3475, 3491, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_154 :
    ltS62_boxOk 10 ⟨3491, 3507, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_155 :
    ltS62_boxOk 10 ⟨3507, 3523, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_156 :
    ltS62_boxOk 10 ⟨3523, 3539, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_157 :
    ltS62_boxOk 10 ⟨3539, 3555, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_158 :
    ltS62_boxOk 10 ⟨3555, 3571, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_159 :
    ltS62_boxOk 10 ⟨3571, 3587, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_160 :
    ltS62_boxOk 10 ⟨3587, 3603, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_161 :
    ltS62_boxOk 10 ⟨3603, 3635, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_162 :
    ltS62_boxOk 10 ⟨3635, 3667, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_163 :
    ltS62_boxOk 10 ⟨3667, 3699, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_164 :
    ltS62_boxOk 10 ⟨3699, 3731, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_165 :
    ltS62_boxOk 10 ⟨3731, 3763, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_166 :
    ltS62_boxOk 10 ⟨3763, 3795, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_167 :
    ltS62_boxOk 10 ⟨3795, 3827, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_168 :
    ltS62_boxOk 10 ⟨3827, 3859, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_169 :
    ltS62_boxOk 10 ⟨3859, 3891, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_170 :
    ltS62_boxOk 10 ⟨3891, 3923, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_171 :
    ltS62_boxOk 10 ⟨3923, 3955, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_172 :
    ltS62_boxOk 10 ⟨3955, 3987, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_173 :
    ltS62_boxOk 10 ⟨3987, 4019, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_174 :
    ltS62_boxOk 10 ⟨4019, 4051, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_175 :
    ltS62_boxOk 10 ⟨4051, 4083, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_176 :
    ltS62_boxOk 10 ⟨4083, 4115, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_177 :
    ltS62_boxOk 10 ⟨4115, 4179, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_178 :
    ltS62_boxOk 10 ⟨4179, 4243, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_179 :
    ltS62_boxOk 10 ⟨4243, 4307, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_180 :
    ltS62_boxOk 10 ⟨4307, 4371, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_181 :
    ltS62_boxOk 10 ⟨4371, 4435, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_182 :
    ltS62_boxOk 10 ⟨4435, 4499, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_183 :
    ltS62_boxOk 10 ⟨4499, 4563, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_184 :
    ltS62_boxOk 10 ⟨4563, 4627, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_185 :
    ltS62_boxOk 10 ⟨4627, 4691, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_186 :
    ltS62_boxOk 10 ⟨4691, 4755, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_187 :
    ltS62_boxOk 10 ⟨4755, 4819, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_188 :
    ltS62_boxOk 10 ⟨4819, 4883, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_189 :
    ltS62_boxOk 10 ⟨4883, 4947, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_190 :
    ltS62_boxOk 10 ⟨4947, 5011, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_191 :
    ltS62_boxOk 10 ⟨5011, 5075, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_192 :
    ltS62_boxOk 10 ⟨5075, 5203, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_193 :
    ltS62_boxOk 10 ⟨5203, 5331, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_194 :
    ltS62_boxOk 10 ⟨5331, 5459, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_195 :
    ltS62_boxOk 10 ⟨5459, 5587, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_196 :
    ltS62_boxOk 10 ⟨5587, 5715, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_197 :
    ltS62_boxOk 10 ⟨5715, 5843, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_198 :
    ltS62_boxOk 10 ⟨5843, 5971, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_199 :
    ltS62_boxOk 10 ⟨5971, 6099, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_200 :
    ltS62_boxOk 10 ⟨6099, 6227, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_201 :
    ltS62_boxOk 10 ⟨6227, 6355, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_202 :
    ltS62_boxOk 10 ⟨6355, 6483, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_203 :
    ltS62_boxOk 10 ⟨6483, 6611, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_204 :
    ltS62_boxOk 10 ⟨6611, 6739, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_205 :
    ltS62_boxOk 10 ⟨6739, 6867, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_206 :
    ltS62_boxOk 10 ⟨6867, 7123, 256, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_207 :
    ltS62_boxOk 10 ⟨7123, 7379, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_208 :
    ltS62_boxOk 10 ⟨7379, 7635, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_209 :
    ltS62_boxOk 10 ⟨7635, 7891, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_210 :
    ltS62_boxOk 10 ⟨7891, 8147, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_211 :
    ltS62_boxOk 10 ⟨8147, 8403, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_212 :
    ltS62_boxOk 10 ⟨8403, 8659, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_213 :
    ltS62_boxOk 10 ⟨8659, 8915, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_214 :
    ltS62_boxOk 10 ⟨8915, 9171, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_215 :
    ltS62_boxOk 10 ⟨9171, 9427, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_216 :
    ltS62_boxOk 10 ⟨9427, 9683, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_217 :
    ltS62_boxOk 10 ⟨9683, 9939, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_218 :
    ltS62_boxOk 10 ⟨9939, 10195, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_219 :
    ltS62_boxOk 10 ⟨10195, 10707, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_220 :
    ltS62_boxOk 10 ⟨10707, 11219, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_221 :
    ltS62_boxOk 10 ⟨11219, 11731, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_222 :
    ltS62_boxOk 10 ⟨11731, 12243, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_223 :
    ltS62_boxOk 10 ⟨12243, 12755, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_224 :
    ltS62_boxOk 10 ⟨12755, 13267, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_225 :
    ltS62_boxOk 10 ⟨13267, 13779, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_226 :
    ltS62_boxOk 10 ⟨13779, 14291, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_227 :
    ltS62_boxOk 10 ⟨14291, 14803, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_228 :
    ltS62_boxOk 10 ⟨14803, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp10_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      10 60 1
      2915 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      10 60 1
      11 1 (ltS62_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_59 <|
  hr
private theorem ltS62_sp10_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      10 60 1
      3155 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      10 60 1
      2915 256 (ltS62_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_119 <|
  hr
private theorem ltS62_sp10_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      10 60 1
      4307 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      10 60 1
      3155 256 (ltS62_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_179 <|
  hr
private theorem ltS62_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      10 60 1
      4307 256 ltS62_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp10_228 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS62_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      10 60 1
      11 1 ltS62_sp10_boxes = true :=
  ltS62_sp10_ok_s0 <|
  ltS62_sp10_ok_s1 <|
  ltS62_sp10_ok_s2 <|
  ltS62_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
