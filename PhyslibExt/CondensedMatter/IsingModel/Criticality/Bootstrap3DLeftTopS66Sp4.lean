/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS66Core

/-!
# Single Spin Chunk 4 for `[0.51680, 0.51700] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS66` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS66_sp10_0 :
    ltS66_boxOk 10 ⟨2816, 2817, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_1 :
    ltS66_boxOk 10 ⟨2817, 2818, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_2 :
    ltS66_boxOk 10 ⟨2818, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_3 :
    ltS66_boxOk 10 ⟨2819, 2820, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_4 :
    ltS66_boxOk 10 ⟨2820, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_5 :
    ltS66_boxOk 10 ⟨2821, 2822, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_6 :
    ltS66_boxOk 10 ⟨2822, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_7 :
    ltS66_boxOk 10 ⟨2823, 2824, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_8 :
    ltS66_boxOk 10 ⟨2824, 2825, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_9 :
    ltS66_boxOk 10 ⟨2825, 2826, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_10 :
    ltS66_boxOk 10 ⟨2826, 2827, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_11 :
    ltS66_boxOk 10 ⟨2827, 2828, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_12 :
    ltS66_boxOk 10 ⟨2828, 2829, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_13 :
    ltS66_boxOk 10 ⟨2829, 2830, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_14 :
    ltS66_boxOk 10 ⟨5660, 5661, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_15 :
    ltS66_boxOk 10 ⟨5661, 5662, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_16 :
    ltS66_boxOk 10 ⟨5662, 5663, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_17 :
    ltS66_boxOk 10 ⟨5663, 5664, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_18 :
    ltS66_boxOk 10 ⟨5664, 5665, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_19 :
    ltS66_boxOk 10 ⟨5665, 5666, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_20 :
    ltS66_boxOk 10 ⟨5666, 5667, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_21 :
    ltS66_boxOk 10 ⟨5667, 5668, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_22 :
    ltS66_boxOk 10 ⟨5668, 5669, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_23 :
    ltS66_boxOk 10 ⟨5669, 5670, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_24 :
    ltS66_boxOk 10 ⟨5670, 5671, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_25 :
    ltS66_boxOk 10 ⟨5671, 5672, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_26 :
    ltS66_boxOk 10 ⟨5672, 5673, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_27 :
    ltS66_boxOk 10 ⟨5673, 5674, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_28 :
    ltS66_boxOk 10 ⟨2837, 2838, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_29 :
    ltS66_boxOk 10 ⟨2838, 2839, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_30 :
    ltS66_boxOk 10 ⟨2839, 2840, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_31 :
    ltS66_boxOk 10 ⟨2840, 2841, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_32 :
    ltS66_boxOk 10 ⟨2841, 2842, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_33 :
    ltS66_boxOk 10 ⟨2842, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_34 :
    ltS66_boxOk 10 ⟨2843, 2844, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_35 :
    ltS66_boxOk 10 ⟨2844, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_36 :
    ltS66_boxOk 10 ⟨2845, 2846, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_37 :
    ltS66_boxOk 10 ⟨2846, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_38 :
    ltS66_boxOk 10 ⟨2847, 2848, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_39 :
    ltS66_boxOk 10 ⟨2848, 2849, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_40 :
    ltS66_boxOk 10 ⟨2849, 2850, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_41 :
    ltS66_boxOk 10 ⟨2850, 2851, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_42 :
    ltS66_boxOk 10 ⟨2851, 2852, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_43 :
    ltS66_boxOk 10 ⟨2852, 2853, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_44 :
    ltS66_boxOk 10 ⟨2853, 2855, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_45 :
    ltS66_boxOk 10 ⟨2855, 2857, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_46 :
    ltS66_boxOk 10 ⟨2857, 2859, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_47 :
    ltS66_boxOk 10 ⟨2859, 2861, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_48 :
    ltS66_boxOk 10 ⟨2861, 2863, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_49 :
    ltS66_boxOk 10 ⟨2863, 2865, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_50 :
    ltS66_boxOk 10 ⟨2865, 2867, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_51 :
    ltS66_boxOk 10 ⟨2867, 2869, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_52 :
    ltS66_boxOk 10 ⟨2869, 2871, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_53 :
    ltS66_boxOk 10 ⟨2871, 2873, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_54 :
    ltS66_boxOk 10 ⟨2873, 2875, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_55 :
    ltS66_boxOk 10 ⟨2875, 2877, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_56 :
    ltS66_boxOk 10 ⟨2877, 2879, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_57 :
    ltS66_boxOk 10 ⟨2879, 2881, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_58 :
    ltS66_boxOk 10 ⟨2881, 2883, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_59 :
    ltS66_boxOk 10 ⟨2883, 2885, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_60 :
    ltS66_boxOk 10 ⟨2885, 2887, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_61 :
    ltS66_boxOk 10 ⟨2887, 2889, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_62 :
    ltS66_boxOk 10 ⟨2889, 2891, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_63 :
    ltS66_boxOk 10 ⟨2891, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_64 :
    ltS66_boxOk 10 ⟨2893, 2895, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_65 :
    ltS66_boxOk 10 ⟨2895, 2897, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_66 :
    ltS66_boxOk 10 ⟨2897, 2899, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_67 :
    ltS66_boxOk 10 ⟨2899, 2901, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_68 :
    ltS66_boxOk 10 ⟨2901, 2903, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_69 :
    ltS66_boxOk 10 ⟨2903, 2905, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_70 :
    ltS66_boxOk 10 ⟨2905, 2907, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_71 :
    ltS66_boxOk 10 ⟨2907, 2911, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_72 :
    ltS66_boxOk 10 ⟨2911, 2915, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_73 :
    ltS66_boxOk 10 ⟨2915, 2919, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_74 :
    ltS66_boxOk 10 ⟨2919, 2923, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_75 :
    ltS66_boxOk 10 ⟨2923, 2927, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_76 :
    ltS66_boxOk 10 ⟨2927, 2931, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_77 :
    ltS66_boxOk 10 ⟨2931, 2935, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_78 :
    ltS66_boxOk 10 ⟨2935, 2939, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_79 :
    ltS66_boxOk 10 ⟨2939, 2943, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_80 :
    ltS66_boxOk 10 ⟨2943, 2947, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_81 :
    ltS66_boxOk 10 ⟨2947, 2951, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_82 :
    ltS66_boxOk 10 ⟨2951, 2955, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_83 :
    ltS66_boxOk 10 ⟨2955, 2959, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_84 :
    ltS66_boxOk 10 ⟨2959, 2963, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_85 :
    ltS66_boxOk 10 ⟨2963, 2967, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_86 :
    ltS66_boxOk 10 ⟨2967, 2971, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_87 :
    ltS66_boxOk 10 ⟨2971, 2975, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_88 :
    ltS66_boxOk 10 ⟨2975, 2979, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_89 :
    ltS66_boxOk 10 ⟨2979, 2983, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_90 :
    ltS66_boxOk 10 ⟨2983, 2987, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_91 :
    ltS66_boxOk 10 ⟨2987, 2991, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_92 :
    ltS66_boxOk 10 ⟨2991, 2995, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_93 :
    ltS66_boxOk 10 ⟨2995, 2999, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_94 :
    ltS66_boxOk 10 ⟨2999, 3003, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_95 :
    ltS66_boxOk 10 ⟨3003, 3007, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_96 :
    ltS66_boxOk 10 ⟨3007, 3011, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_97 :
    ltS66_boxOk 10 ⟨3011, 3015, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_98 :
    ltS66_boxOk 10 ⟨3015, 3019, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_99 :
    ltS66_boxOk 10 ⟨3019, 3023, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_100 :
    ltS66_boxOk 10 ⟨3023, 3027, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_101 :
    ltS66_boxOk 10 ⟨3027, 3031, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_102 :
    ltS66_boxOk 10 ⟨3031, 3035, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_103 :
    ltS66_boxOk 10 ⟨3035, 3039, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_104 :
    ltS66_boxOk 10 ⟨3039, 3043, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_105 :
    ltS66_boxOk 10 ⟨3043, 3047, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_106 :
    ltS66_boxOk 10 ⟨3047, 3051, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_107 :
    ltS66_boxOk 10 ⟨3051, 3055, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_108 :
    ltS66_boxOk 10 ⟨3055, 3059, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_109 :
    ltS66_boxOk 10 ⟨3059, 3063, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_110 :
    ltS66_boxOk 10 ⟨3063, 3067, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_111 :
    ltS66_boxOk 10 ⟨3067, 3071, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_112 :
    ltS66_boxOk 10 ⟨3071, 3075, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_113 :
    ltS66_boxOk 10 ⟨3075, 3079, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_114 :
    ltS66_boxOk 10 ⟨3079, 3083, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_115 :
    ltS66_boxOk 10 ⟨3083, 3087, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_116 :
    ltS66_boxOk 10 ⟨3087, 3091, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_117 :
    ltS66_boxOk 10 ⟨3091, 3095, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_118 :
    ltS66_boxOk 10 ⟨3095, 3099, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_119 :
    ltS66_boxOk 10 ⟨3099, 3103, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_120 :
    ltS66_boxOk 10 ⟨3103, 3107, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_121 :
    ltS66_boxOk 10 ⟨3107, 3111, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_122 :
    ltS66_boxOk 10 ⟨3111, 3115, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_123 :
    ltS66_boxOk 10 ⟨3115, 3119, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_124 :
    ltS66_boxOk 10 ⟨3119, 3123, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_125 :
    ltS66_boxOk 10 ⟨3123, 3127, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_126 :
    ltS66_boxOk 10 ⟨3127, 3131, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_127 :
    ltS66_boxOk 10 ⟨3131, 3135, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_128 :
    ltS66_boxOk 10 ⟨3135, 3139, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_129 :
    ltS66_boxOk 10 ⟨3139, 3143, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_130 :
    ltS66_boxOk 10 ⟨3143, 3147, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_131 :
    ltS66_boxOk 10 ⟨3147, 3151, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_132 :
    ltS66_boxOk 10 ⟨3151, 3155, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_133 :
    ltS66_boxOk 10 ⟨3155, 3159, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_134 :
    ltS66_boxOk 10 ⟨3159, 3163, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_135 :
    ltS66_boxOk 10 ⟨3163, 3167, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_136 :
    ltS66_boxOk 10 ⟨3167, 3171, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_137 :
    ltS66_boxOk 10 ⟨3171, 3175, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_138 :
    ltS66_boxOk 10 ⟨3175, 3179, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_139 :
    ltS66_boxOk 10 ⟨3179, 3187, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_140 :
    ltS66_boxOk 10 ⟨3187, 3195, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_141 :
    ltS66_boxOk 10 ⟨3195, 3203, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_142 :
    ltS66_boxOk 10 ⟨3203, 3211, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_143 :
    ltS66_boxOk 10 ⟨3211, 3219, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_144 :
    ltS66_boxOk 10 ⟨3219, 3227, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_145 :
    ltS66_boxOk 10 ⟨3227, 3235, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_146 :
    ltS66_boxOk 10 ⟨3235, 3243, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_147 :
    ltS66_boxOk 10 ⟨3243, 3251, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_148 :
    ltS66_boxOk 10 ⟨3251, 3259, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_149 :
    ltS66_boxOk 10 ⟨3259, 3267, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_150 :
    ltS66_boxOk 10 ⟨3267, 3275, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_151 :
    ltS66_boxOk 10 ⟨3275, 3283, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_152 :
    ltS66_boxOk 10 ⟨3283, 3291, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_153 :
    ltS66_boxOk 10 ⟨3291, 3299, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_154 :
    ltS66_boxOk 10 ⟨3299, 3307, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_155 :
    ltS66_boxOk 10 ⟨3307, 3315, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_156 :
    ltS66_boxOk 10 ⟨3315, 3323, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_157 :
    ltS66_boxOk 10 ⟨3323, 3331, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_158 :
    ltS66_boxOk 10 ⟨3331, 3339, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_159 :
    ltS66_boxOk 10 ⟨3339, 3355, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_160 :
    ltS66_boxOk 10 ⟨3355, 3371, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_161 :
    ltS66_boxOk 10 ⟨3371, 3387, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_162 :
    ltS66_boxOk 10 ⟨3387, 3403, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_163 :
    ltS66_boxOk 10 ⟨3403, 3419, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_164 :
    ltS66_boxOk 10 ⟨3419, 3435, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_165 :
    ltS66_boxOk 10 ⟨3435, 3451, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_166 :
    ltS66_boxOk 10 ⟨3451, 3467, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_167 :
    ltS66_boxOk 10 ⟨3467, 3483, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_168 :
    ltS66_boxOk 10 ⟨3483, 3499, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_169 :
    ltS66_boxOk 10 ⟨3499, 3515, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_170 :
    ltS66_boxOk 10 ⟨3515, 3531, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_171 :
    ltS66_boxOk 10 ⟨3531, 3547, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_172 :
    ltS66_boxOk 10 ⟨3547, 3563, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_173 :
    ltS66_boxOk 10 ⟨3563, 3579, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_174 :
    ltS66_boxOk 10 ⟨3579, 3595, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_175 :
    ltS66_boxOk 10 ⟨3595, 3611, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_176 :
    ltS66_boxOk 10 ⟨3611, 3643, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_177 :
    ltS66_boxOk 10 ⟨3643, 3675, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_178 :
    ltS66_boxOk 10 ⟨3675, 3707, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_179 :
    ltS66_boxOk 10 ⟨3707, 3739, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_180 :
    ltS66_boxOk 10 ⟨3739, 3771, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_181 :
    ltS66_boxOk 10 ⟨3771, 3803, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_182 :
    ltS66_boxOk 10 ⟨3803, 3835, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_183 :
    ltS66_boxOk 10 ⟨3835, 3867, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_184 :
    ltS66_boxOk 10 ⟨3867, 3899, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_185 :
    ltS66_boxOk 10 ⟨3899, 3931, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_186 :
    ltS66_boxOk 10 ⟨3931, 3963, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_187 :
    ltS66_boxOk 10 ⟨3963, 3995, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_188 :
    ltS66_boxOk 10 ⟨3995, 4027, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_189 :
    ltS66_boxOk 10 ⟨4027, 4059, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_190 :
    ltS66_boxOk 10 ⟨4059, 4091, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_191 :
    ltS66_boxOk 10 ⟨4091, 4123, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_192 :
    ltS66_boxOk 10 ⟨4123, 4187, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_193 :
    ltS66_boxOk 10 ⟨4187, 4251, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_194 :
    ltS66_boxOk 10 ⟨4251, 4315, 256, 22, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_195 :
    ltS66_boxOk 10 ⟨4315, 4379, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_196 :
    ltS66_boxOk 10 ⟨4379, 4443, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_197 :
    ltS66_boxOk 10 ⟨4443, 4507, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_198 :
    ltS66_boxOk 10 ⟨4507, 4571, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_199 :
    ltS66_boxOk 10 ⟨4571, 4635, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_200 :
    ltS66_boxOk 10 ⟨4635, 4699, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_201 :
    ltS66_boxOk 10 ⟨4699, 4763, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_202 :
    ltS66_boxOk 10 ⟨4763, 4827, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_203 :
    ltS66_boxOk 10 ⟨4827, 4891, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_204 :
    ltS66_boxOk 10 ⟨4891, 4955, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_205 :
    ltS66_boxOk 10 ⟨4955, 5019, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_206 :
    ltS66_boxOk 10 ⟨5019, 5083, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_207 :
    ltS66_boxOk 10 ⟨5083, 5211, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_208 :
    ltS66_boxOk 10 ⟨5211, 5339, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_209 :
    ltS66_boxOk 10 ⟨5339, 5467, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_210 :
    ltS66_boxOk 10 ⟨5467, 5595, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_211 :
    ltS66_boxOk 10 ⟨5595, 5723, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_212 :
    ltS66_boxOk 10 ⟨5723, 5851, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_213 :
    ltS66_boxOk 10 ⟨5851, 5979, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_214 :
    ltS66_boxOk 10 ⟨5979, 6107, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_215 :
    ltS66_boxOk 10 ⟨6107, 6235, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_216 :
    ltS66_boxOk 10 ⟨6235, 6363, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_217 :
    ltS66_boxOk 10 ⟨6363, 6491, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_218 :
    ltS66_boxOk 10 ⟨6491, 6619, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_219 :
    ltS66_boxOk 10 ⟨6619, 6747, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_220 :
    ltS66_boxOk 10 ⟨6747, 6875, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_221 :
    ltS66_boxOk 10 ⟨6875, 7131, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_222 :
    ltS66_boxOk 10 ⟨7131, 7387, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_223 :
    ltS66_boxOk 10 ⟨7387, 7643, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_224 :
    ltS66_boxOk 10 ⟨7643, 7899, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_225 :
    ltS66_boxOk 10 ⟨7899, 8155, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_226 :
    ltS66_boxOk 10 ⟨8155, 8411, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_227 :
    ltS66_boxOk 10 ⟨8411, 8667, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_228 :
    ltS66_boxOk 10 ⟨8667, 8923, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_229 :
    ltS66_boxOk 10 ⟨8923, 9179, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_230 :
    ltS66_boxOk 10 ⟨9179, 9435, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_231 :
    ltS66_boxOk 10 ⟨9435, 9691, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_232 :
    ltS66_boxOk 10 ⟨9691, 9947, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_233 :
    ltS66_boxOk 10 ⟨9947, 10203, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_234 :
    ltS66_boxOk 10 ⟨10203, 10715, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_235 :
    ltS66_boxOk 10 ⟨10715, 11227, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_236 :
    ltS66_boxOk 10 ⟨11227, 11739, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_237 :
    ltS66_boxOk 10 ⟨11739, 12251, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_238 :
    ltS66_boxOk 10 ⟨12251, 12763, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_239 :
    ltS66_boxOk 10 ⟨12763, 13275, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_240 :
    ltS66_boxOk 10 ⟨13275, 13787, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_241 :
    ltS66_boxOk 10 ⟨13787, 14299, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_242 :
    ltS66_boxOk 10 ⟨14299, 14811, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_243 :
    ltS66_boxOk 10 ⟨14811, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp10_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      10 60 1
      2885 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      10 60 1
      11 1 (ltS66_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_59 <|
  hr
private theorem ltS66_sp10_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      10 60 1
      3103 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      10 60 1
      2885 256 (ltS66_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_119 <|
  hr
private theorem ltS66_sp10_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      10 60 1
      3739 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      10 60 1
      3103 256 (ltS66_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_179 <|
  hr
private theorem ltS66_sp10_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      10 60 1
      13275 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      10 60 1
      3739 256 (ltS66_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_239 <|
  hr
private theorem ltS66_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      10 60 1
      13275 256 ltS66_sp10_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp10_243 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS66_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      10 60 1
      11 1 ltS66_sp10_boxes = true :=
  ltS66_sp10_ok_s0 <|
  ltS66_sp10_ok_s1 <|
  ltS66_sp10_ok_s2 <|
  ltS66_sp10_ok_s3 <|
  ltS66_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
