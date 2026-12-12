/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS54Core

/-!
# Single Spin Chunk 4 for `[0.5140, 0.5145] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS54` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS54_sp10_0 :
    ltS54_boxOk 10 ⟨2816, 2817, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_1 :
    ltS54_boxOk 10 ⟨2817, 2818, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_2 :
    ltS54_boxOk 10 ⟨2818, 2819, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_3 :
    ltS54_boxOk 10 ⟨2819, 2820, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_4 :
    ltS54_boxOk 10 ⟨2820, 2821, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_5 :
    ltS54_boxOk 10 ⟨2821, 2822, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_6 :
    ltS54_boxOk 10 ⟨2822, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_7 :
    ltS54_boxOk 10 ⟨2823, 2824, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_8 :
    ltS54_boxOk 10 ⟨2824, 2825, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_9 :
    ltS54_boxOk 10 ⟨2825, 2826, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_10 :
    ltS54_boxOk 10 ⟨2826, 2827, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_11 :
    ltS54_boxOk 10 ⟨2827, 2828, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_12 :
    ltS54_boxOk 10 ⟨2828, 2829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_13 :
    ltS54_boxOk 10 ⟨2829, 2830, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_14 :
    ltS54_boxOk 10 ⟨2830, 2831, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_15 :
    ltS54_boxOk 10 ⟨2831, 2832, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_16 :
    ltS54_boxOk 10 ⟨2832, 2833, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_17 :
    ltS54_boxOk 10 ⟨2833, 2834, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_18 :
    ltS54_boxOk 10 ⟨2834, 2835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_19 :
    ltS54_boxOk 10 ⟨2835, 2836, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_20 :
    ltS54_boxOk 10 ⟨2836, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_21 :
    ltS54_boxOk 10 ⟨2837, 2839, 256, 25, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_22 :
    ltS54_boxOk 10 ⟨2839, 2841, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_23 :
    ltS54_boxOk 10 ⟨2841, 2843, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_24 :
    ltS54_boxOk 10 ⟨2843, 2845, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_25 :
    ltS54_boxOk 10 ⟨2845, 2847, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_26 :
    ltS54_boxOk 10 ⟨2847, 2849, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_27 :
    ltS54_boxOk 10 ⟨2849, 2851, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_28 :
    ltS54_boxOk 10 ⟨2851, 2853, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_29 :
    ltS54_boxOk 10 ⟨2853, 2855, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_30 :
    ltS54_boxOk 10 ⟨2855, 2857, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_31 :
    ltS54_boxOk 10 ⟨2857, 2859, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_32 :
    ltS54_boxOk 10 ⟨2859, 2861, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_33 :
    ltS54_boxOk 10 ⟨2861, 2863, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_34 :
    ltS54_boxOk 10 ⟨2863, 2865, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_35 :
    ltS54_boxOk 10 ⟨2865, 2867, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_36 :
    ltS54_boxOk 10 ⟨2867, 2869, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_37 :
    ltS54_boxOk 10 ⟨2869, 2871, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_38 :
    ltS54_boxOk 10 ⟨2871, 2873, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_39 :
    ltS54_boxOk 10 ⟨2873, 2875, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_40 :
    ltS54_boxOk 10 ⟨2875, 2877, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_41 :
    ltS54_boxOk 10 ⟨2877, 2879, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_42 :
    ltS54_boxOk 10 ⟨2879, 2881, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_43 :
    ltS54_boxOk 10 ⟨2881, 2883, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_44 :
    ltS54_boxOk 10 ⟨2883, 2885, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_45 :
    ltS54_boxOk 10 ⟨2885, 2887, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_46 :
    ltS54_boxOk 10 ⟨2887, 2889, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_47 :
    ltS54_boxOk 10 ⟨2889, 2891, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_48 :
    ltS54_boxOk 10 ⟨2891, 2893, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_49 :
    ltS54_boxOk 10 ⟨2893, 2895, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_50 :
    ltS54_boxOk 10 ⟨2895, 2897, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_51 :
    ltS54_boxOk 10 ⟨2897, 2899, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_52 :
    ltS54_boxOk 10 ⟨2899, 2901, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_53 :
    ltS54_boxOk 10 ⟨2901, 2903, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_54 :
    ltS54_boxOk 10 ⟨2903, 2905, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_55 :
    ltS54_boxOk 10 ⟨2905, 2907, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_56 :
    ltS54_boxOk 10 ⟨2907, 2909, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_57 :
    ltS54_boxOk 10 ⟨2909, 2911, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_58 :
    ltS54_boxOk 10 ⟨2911, 2913, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_59 :
    ltS54_boxOk 10 ⟨2913, 2915, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_60 :
    ltS54_boxOk 10 ⟨2915, 2917, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_61 :
    ltS54_boxOk 10 ⟨2917, 2919, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_62 :
    ltS54_boxOk 10 ⟨2919, 2921, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_63 :
    ltS54_boxOk 10 ⟨2921, 2923, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_64 :
    ltS54_boxOk 10 ⟨2923, 2925, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_65 :
    ltS54_boxOk 10 ⟨2925, 2927, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_66 :
    ltS54_boxOk 10 ⟨2927, 2929, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_67 :
    ltS54_boxOk 10 ⟨2929, 2931, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_68 :
    ltS54_boxOk 10 ⟨2931, 2933, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_69 :
    ltS54_boxOk 10 ⟨2933, 2935, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_70 :
    ltS54_boxOk 10 ⟨2935, 2937, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_71 :
    ltS54_boxOk 10 ⟨2937, 2939, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_72 :
    ltS54_boxOk 10 ⟨2939, 2941, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_73 :
    ltS54_boxOk 10 ⟨2941, 2943, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_74 :
    ltS54_boxOk 10 ⟨2943, 2945, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_75 :
    ltS54_boxOk 10 ⟨2945, 2947, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_76 :
    ltS54_boxOk 10 ⟨2947, 2949, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_77 :
    ltS54_boxOk 10 ⟨2949, 2951, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_78 :
    ltS54_boxOk 10 ⟨2951, 2953, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_79 :
    ltS54_boxOk 10 ⟨2953, 2955, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_80 :
    ltS54_boxOk 10 ⟨2955, 2957, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_81 :
    ltS54_boxOk 10 ⟨2957, 2959, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_82 :
    ltS54_boxOk 10 ⟨2959, 2961, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_83 :
    ltS54_boxOk 10 ⟨2961, 2963, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_84 :
    ltS54_boxOk 10 ⟨2963, 2965, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_85 :
    ltS54_boxOk 10 ⟨2965, 2967, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_86 :
    ltS54_boxOk 10 ⟨2967, 2969, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_87 :
    ltS54_boxOk 10 ⟨2969, 2971, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_88 :
    ltS54_boxOk 10 ⟨2971, 2973, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_89 :
    ltS54_boxOk 10 ⟨2973, 2975, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_90 :
    ltS54_boxOk 10 ⟨2975, 2977, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_91 :
    ltS54_boxOk 10 ⟨2977, 2979, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_92 :
    ltS54_boxOk 10 ⟨2979, 2981, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_93 :
    ltS54_boxOk 10 ⟨2981, 2983, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_94 :
    ltS54_boxOk 10 ⟨2983, 2985, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_95 :
    ltS54_boxOk 10 ⟨2985, 2987, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_96 :
    ltS54_boxOk 10 ⟨2987, 2989, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_97 :
    ltS54_boxOk 10 ⟨2989, 2991, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_98 :
    ltS54_boxOk 10 ⟨2991, 2993, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_99 :
    ltS54_boxOk 10 ⟨2993, 2995, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_100 :
    ltS54_boxOk 10 ⟨2995, 2997, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_101 :
    ltS54_boxOk 10 ⟨2997, 2999, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_102 :
    ltS54_boxOk 10 ⟨2999, 3001, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_103 :
    ltS54_boxOk 10 ⟨3001, 3003, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_104 :
    ltS54_boxOk 10 ⟨3003, 3005, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_105 :
    ltS54_boxOk 10 ⟨3005, 3007, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_106 :
    ltS54_boxOk 10 ⟨3007, 3009, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_107 :
    ltS54_boxOk 10 ⟨3009, 3011, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_108 :
    ltS54_boxOk 10 ⟨3011, 3015, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_109 :
    ltS54_boxOk 10 ⟨3015, 3019, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_110 :
    ltS54_boxOk 10 ⟨3019, 3023, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_111 :
    ltS54_boxOk 10 ⟨3023, 3027, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_112 :
    ltS54_boxOk 10 ⟨3027, 3031, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_113 :
    ltS54_boxOk 10 ⟨3031, 3035, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_114 :
    ltS54_boxOk 10 ⟨3035, 3039, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_115 :
    ltS54_boxOk 10 ⟨3039, 3043, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_116 :
    ltS54_boxOk 10 ⟨3043, 3047, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_117 :
    ltS54_boxOk 10 ⟨3047, 3051, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_118 :
    ltS54_boxOk 10 ⟨3051, 3055, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_119 :
    ltS54_boxOk 10 ⟨3055, 3059, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_120 :
    ltS54_boxOk 10 ⟨3059, 3063, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_121 :
    ltS54_boxOk 10 ⟨3063, 3067, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_122 :
    ltS54_boxOk 10 ⟨3067, 3071, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_123 :
    ltS54_boxOk 10 ⟨3071, 3075, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_124 :
    ltS54_boxOk 10 ⟨3075, 3079, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_125 :
    ltS54_boxOk 10 ⟨3079, 3083, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_126 :
    ltS54_boxOk 10 ⟨3083, 3087, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_127 :
    ltS54_boxOk 10 ⟨3087, 3091, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_128 :
    ltS54_boxOk 10 ⟨3091, 3095, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_129 :
    ltS54_boxOk 10 ⟨3095, 3099, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_130 :
    ltS54_boxOk 10 ⟨3099, 3103, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_131 :
    ltS54_boxOk 10 ⟨3103, 3107, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_132 :
    ltS54_boxOk 10 ⟨3107, 3111, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_133 :
    ltS54_boxOk 10 ⟨3111, 3115, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_134 :
    ltS54_boxOk 10 ⟨3115, 3119, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_135 :
    ltS54_boxOk 10 ⟨3119, 3123, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_136 :
    ltS54_boxOk 10 ⟨3123, 3131, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_137 :
    ltS54_boxOk 10 ⟨3131, 3139, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_138 :
    ltS54_boxOk 10 ⟨3139, 3147, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_139 :
    ltS54_boxOk 10 ⟨3147, 3155, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_140 :
    ltS54_boxOk 10 ⟨3155, 3163, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_141 :
    ltS54_boxOk 10 ⟨3163, 3171, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_142 :
    ltS54_boxOk 10 ⟨3171, 3179, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_143 :
    ltS54_boxOk 10 ⟨3179, 3187, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_144 :
    ltS54_boxOk 10 ⟨3187, 3195, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_145 :
    ltS54_boxOk 10 ⟨3195, 3203, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_146 :
    ltS54_boxOk 10 ⟨3203, 3211, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_147 :
    ltS54_boxOk 10 ⟨3211, 3219, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_148 :
    ltS54_boxOk 10 ⟨3219, 3227, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_149 :
    ltS54_boxOk 10 ⟨3227, 3235, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_150 :
    ltS54_boxOk 10 ⟨3235, 3243, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_151 :
    ltS54_boxOk 10 ⟨3243, 3251, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_152 :
    ltS54_boxOk 10 ⟨3251, 3259, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_153 :
    ltS54_boxOk 10 ⟨3259, 3267, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_154 :
    ltS54_boxOk 10 ⟨3267, 3275, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_155 :
    ltS54_boxOk 10 ⟨3275, 3291, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_156 :
    ltS54_boxOk 10 ⟨3291, 3307, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_157 :
    ltS54_boxOk 10 ⟨3307, 3323, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_158 :
    ltS54_boxOk 10 ⟨3323, 3339, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_159 :
    ltS54_boxOk 10 ⟨3339, 3355, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_160 :
    ltS54_boxOk 10 ⟨3355, 3371, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_161 :
    ltS54_boxOk 10 ⟨3371, 3387, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_162 :
    ltS54_boxOk 10 ⟨3387, 3403, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_163 :
    ltS54_boxOk 10 ⟨3403, 3419, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_164 :
    ltS54_boxOk 10 ⟨3419, 3435, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_165 :
    ltS54_boxOk 10 ⟨3435, 3451, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_166 :
    ltS54_boxOk 10 ⟨3451, 3467, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_167 :
    ltS54_boxOk 10 ⟨3467, 3483, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_168 :
    ltS54_boxOk 10 ⟨3483, 3499, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_169 :
    ltS54_boxOk 10 ⟨3499, 3515, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_170 :
    ltS54_boxOk 10 ⟨3515, 3531, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_171 :
    ltS54_boxOk 10 ⟨3531, 3563, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_172 :
    ltS54_boxOk 10 ⟨3563, 3595, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_173 :
    ltS54_boxOk 10 ⟨3595, 3627, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_174 :
    ltS54_boxOk 10 ⟨3627, 3659, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_175 :
    ltS54_boxOk 10 ⟨3659, 3691, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_176 :
    ltS54_boxOk 10 ⟨3691, 3723, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_177 :
    ltS54_boxOk 10 ⟨3723, 3755, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_178 :
    ltS54_boxOk 10 ⟨3755, 3787, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_179 :
    ltS54_boxOk 10 ⟨3787, 3819, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_180 :
    ltS54_boxOk 10 ⟨3819, 3851, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_181 :
    ltS54_boxOk 10 ⟨3851, 3883, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_182 :
    ltS54_boxOk 10 ⟨3883, 3915, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_183 :
    ltS54_boxOk 10 ⟨3915, 3947, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_184 :
    ltS54_boxOk 10 ⟨3947, 3979, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_185 :
    ltS54_boxOk 10 ⟨3979, 4043, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_186 :
    ltS54_boxOk 10 ⟨4043, 4107, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_187 :
    ltS54_boxOk 10 ⟨4107, 4171, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_188 :
    ltS54_boxOk 10 ⟨4171, 4235, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_189 :
    ltS54_boxOk 10 ⟨4235, 4299, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_190 :
    ltS54_boxOk 10 ⟨4299, 4363, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_191 :
    ltS54_boxOk 10 ⟨4363, 4427, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_192 :
    ltS54_boxOk 10 ⟨4427, 4491, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_193 :
    ltS54_boxOk 10 ⟨4491, 4555, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_194 :
    ltS54_boxOk 10 ⟨4555, 4619, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_195 :
    ltS54_boxOk 10 ⟨4619, 4683, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_196 :
    ltS54_boxOk 10 ⟨4683, 4747, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_197 :
    ltS54_boxOk 10 ⟨4747, 4875, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_198 :
    ltS54_boxOk 10 ⟨4875, 5003, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_199 :
    ltS54_boxOk 10 ⟨5003, 5131, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_200 :
    ltS54_boxOk 10 ⟨5131, 5259, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_201 :
    ltS54_boxOk 10 ⟨5259, 5387, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_202 :
    ltS54_boxOk 10 ⟨5387, 5515, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_203 :
    ltS54_boxOk 10 ⟨5515, 5643, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_204 :
    ltS54_boxOk 10 ⟨5643, 5771, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_205 :
    ltS54_boxOk 10 ⟨5771, 5899, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_206 :
    ltS54_boxOk 10 ⟨5899, 6027, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_207 :
    ltS54_boxOk 10 ⟨6027, 6155, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_208 :
    ltS54_boxOk 10 ⟨6155, 6283, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_209 :
    ltS54_boxOk 10 ⟨6283, 6539, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_210 :
    ltS54_boxOk 10 ⟨6539, 6795, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_211 :
    ltS54_boxOk 10 ⟨6795, 7051, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_212 :
    ltS54_boxOk 10 ⟨7051, 7307, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_213 :
    ltS54_boxOk 10 ⟨7307, 7563, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_214 :
    ltS54_boxOk 10 ⟨7563, 7819, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_215 :
    ltS54_boxOk 10 ⟨7819, 8075, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_216 :
    ltS54_boxOk 10 ⟨8075, 8331, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_217 :
    ltS54_boxOk 10 ⟨8331, 8587, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_218 :
    ltS54_boxOk 10 ⟨8587, 8843, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_219 :
    ltS54_boxOk 10 ⟨8843, 9099, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_220 :
    ltS54_boxOk 10 ⟨9099, 9611, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_221 :
    ltS54_boxOk 10 ⟨9611, 10123, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_222 :
    ltS54_boxOk 10 ⟨10123, 10635, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_223 :
    ltS54_boxOk 10 ⟨10635, 11147, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_224 :
    ltS54_boxOk 10 ⟨11147, 11659, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_225 :
    ltS54_boxOk 10 ⟨11659, 12171, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_226 :
    ltS54_boxOk 10 ⟨12171, 12683, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_227 :
    ltS54_boxOk 10 ⟨12683, 13195, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_228 :
    ltS54_boxOk 10 ⟨13195, 13707, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_229 :
    ltS54_boxOk 10 ⟨13707, 14219, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_230 :
    ltS54_boxOk 10 ⟨14219, 14731, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_231 :
    ltS54_boxOk 10 ⟨14731, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp10_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      10 60 1
      2915 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      10 60 1
      11 1 (ltS54_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_59 <|
  hr
private theorem ltS54_sp10_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      10 60 1
      3059 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      10 60 1
      2915 256 (ltS54_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_119 <|
  hr
private theorem ltS54_sp10_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      10 60 1
      3819 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      10 60 1
      3059 256 (ltS54_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_179 <|
  hr
private theorem ltS54_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      10 60 1
      3819 256 ltS54_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp10_231 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS54_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      10 60 1
      11 1 ltS54_sp10_boxes = true :=
  ltS54_sp10_ok_s0 <|
  ltS54_sp10_ok_s1 <|
  ltS54_sp10_ok_s2 <|
  ltS54_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
