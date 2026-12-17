/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1aCore

/-!
# Single-Correlator Spinning Continuum Chunk 4 for `[0.5177, 0.51805] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `top_1a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1a_sp10_0 :
    top_1a_boxOk 10 ⟨1408, 1409, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_1 :
    top_1a_boxOk 10 ⟨2818, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_2 :
    top_1a_boxOk 10 ⟨2819, 2820, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_3 :
    top_1a_boxOk 10 ⟨2820, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_4 :
    top_1a_boxOk 10 ⟨2821, 2822, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_5 :
    top_1a_boxOk 10 ⟨2822, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_6 :
    top_1a_boxOk 10 ⟨2823, 2824, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_7 :
    top_1a_boxOk 10 ⟨2824, 2825, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_8 :
    top_1a_boxOk 10 ⟨2825, 2826, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_9 :
    top_1a_boxOk 10 ⟨2826, 2827, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_10 :
    top_1a_boxOk 10 ⟨2827, 2828, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_11 :
    top_1a_boxOk 10 ⟨2828, 2829, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_12 :
    top_1a_boxOk 10 ⟨2829, 2830, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_13 :
    top_1a_boxOk 10 ⟨2830, 2831, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_14 :
    top_1a_boxOk 10 ⟨2831, 2832, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_15 :
    top_1a_boxOk 10 ⟨2832, 2833, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_16 :
    top_1a_boxOk 10 ⟨2833, 2834, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_17 :
    top_1a_boxOk 10 ⟨2834, 2835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_18 :
    top_1a_boxOk 10 ⟨2835, 2836, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_19 :
    top_1a_boxOk 10 ⟨2836, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_20 :
    top_1a_boxOk 10 ⟨2837, 2838, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_21 :
    top_1a_boxOk 10 ⟨2838, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_22 :
    top_1a_boxOk 10 ⟨2839, 2841, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_23 :
    top_1a_boxOk 10 ⟨2841, 2843, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_24 :
    top_1a_boxOk 10 ⟨2843, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_25 :
    top_1a_boxOk 10 ⟨2845, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_26 :
    top_1a_boxOk 10 ⟨2847, 2849, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_27 :
    top_1a_boxOk 10 ⟨2849, 2851, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_28 :
    top_1a_boxOk 10 ⟨2851, 2853, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_29 :
    top_1a_boxOk 10 ⟨2853, 2855, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_30 :
    top_1a_boxOk 10 ⟨2855, 2857, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_31 :
    top_1a_boxOk 10 ⟨2857, 2859, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_32 :
    top_1a_boxOk 10 ⟨2859, 2861, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_33 :
    top_1a_boxOk 10 ⟨2861, 2863, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_34 :
    top_1a_boxOk 10 ⟨2863, 2865, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_35 :
    top_1a_boxOk 10 ⟨2865, 2867, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_36 :
    top_1a_boxOk 10 ⟨2867, 2871, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_37 :
    top_1a_boxOk 10 ⟨2871, 2875, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_38 :
    top_1a_boxOk 10 ⟨2875, 2879, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_39 :
    top_1a_boxOk 10 ⟨2879, 2883, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_40 :
    top_1a_boxOk 10 ⟨2883, 2887, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_41 :
    top_1a_boxOk 10 ⟨2887, 2891, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_42 :
    top_1a_boxOk 10 ⟨2891, 2895, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_43 :
    top_1a_boxOk 10 ⟨2895, 2899, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_44 :
    top_1a_boxOk 10 ⟨2899, 2903, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_45 :
    top_1a_boxOk 10 ⟨2903, 2907, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_46 :
    top_1a_boxOk 10 ⟨2907, 2911, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_47 :
    top_1a_boxOk 10 ⟨2911, 2915, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_48 :
    top_1a_boxOk 10 ⟨2915, 2919, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_49 :
    top_1a_boxOk 10 ⟨2919, 2923, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_50 :
    top_1a_boxOk 10 ⟨2923, 2927, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_51 :
    top_1a_boxOk 10 ⟨2927, 2931, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_52 :
    top_1a_boxOk 10 ⟨2931, 2935, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_53 :
    top_1a_boxOk 10 ⟨2935, 2939, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_54 :
    top_1a_boxOk 10 ⟨2939, 2943, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_55 :
    top_1a_boxOk 10 ⟨2943, 2947, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_56 :
    top_1a_boxOk 10 ⟨2947, 2951, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_57 :
    top_1a_boxOk 10 ⟨2951, 2955, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_58 :
    top_1a_boxOk 10 ⟨2955, 2959, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_59 :
    top_1a_boxOk 10 ⟨2959, 2963, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_60 :
    top_1a_boxOk 10 ⟨2963, 2967, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_61 :
    top_1a_boxOk 10 ⟨2967, 2971, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_62 :
    top_1a_boxOk 10 ⟨2971, 2975, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_63 :
    top_1a_boxOk 10 ⟨2975, 2979, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_64 :
    top_1a_boxOk 10 ⟨2979, 2983, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_65 :
    top_1a_boxOk 10 ⟨2983, 2987, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_66 :
    top_1a_boxOk 10 ⟨2987, 2991, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_67 :
    top_1a_boxOk 10 ⟨2991, 2995, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_68 :
    top_1a_boxOk 10 ⟨2995, 2999, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_69 :
    top_1a_boxOk 10 ⟨2999, 3003, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_70 :
    top_1a_boxOk 10 ⟨3003, 3007, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_71 :
    top_1a_boxOk 10 ⟨3007, 3011, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_72 :
    top_1a_boxOk 10 ⟨3011, 3015, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_73 :
    top_1a_boxOk 10 ⟨3015, 3019, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_74 :
    top_1a_boxOk 10 ⟨3019, 3023, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_75 :
    top_1a_boxOk 10 ⟨3023, 3027, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_76 :
    top_1a_boxOk 10 ⟨3027, 3031, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_77 :
    top_1a_boxOk 10 ⟨3031, 3035, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_78 :
    top_1a_boxOk 10 ⟨3035, 3039, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_79 :
    top_1a_boxOk 10 ⟨3039, 3043, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_80 :
    top_1a_boxOk 10 ⟨3043, 3047, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_81 :
    top_1a_boxOk 10 ⟨3047, 3051, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_82 :
    top_1a_boxOk 10 ⟨3051, 3055, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_83 :
    top_1a_boxOk 10 ⟨3055, 3059, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_84 :
    top_1a_boxOk 10 ⟨3059, 3063, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_85 :
    top_1a_boxOk 10 ⟨3063, 3067, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_86 :
    top_1a_boxOk 10 ⟨3067, 3071, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_87 :
    top_1a_boxOk 10 ⟨3071, 3075, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_88 :
    top_1a_boxOk 10 ⟨3075, 3079, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_89 :
    top_1a_boxOk 10 ⟨3079, 3083, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_90 :
    top_1a_boxOk 10 ⟨3083, 3087, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_91 :
    top_1a_boxOk 10 ⟨3087, 3091, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_92 :
    top_1a_boxOk 10 ⟨3091, 3095, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_93 :
    top_1a_boxOk 10 ⟨3095, 3099, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_94 :
    top_1a_boxOk 10 ⟨3099, 3103, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_95 :
    top_1a_boxOk 10 ⟨3103, 3107, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_96 :
    top_1a_boxOk 10 ⟨3107, 3111, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_97 :
    top_1a_boxOk 10 ⟨3111, 3115, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_98 :
    top_1a_boxOk 10 ⟨3115, 3119, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_99 :
    top_1a_boxOk 10 ⟨3119, 3123, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_100 :
    top_1a_boxOk 10 ⟨3123, 3127, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_101 :
    top_1a_boxOk 10 ⟨3127, 3131, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_102 :
    top_1a_boxOk 10 ⟨3131, 3135, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_103 :
    top_1a_boxOk 10 ⟨3135, 3139, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_104 :
    top_1a_boxOk 10 ⟨3139, 3143, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_105 :
    top_1a_boxOk 10 ⟨3143, 3147, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_106 :
    top_1a_boxOk 10 ⟨3147, 3151, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_107 :
    top_1a_boxOk 10 ⟨3151, 3155, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_108 :
    top_1a_boxOk 10 ⟨3155, 3159, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_109 :
    top_1a_boxOk 10 ⟨3159, 3163, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_110 :
    top_1a_boxOk 10 ⟨3163, 3167, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_111 :
    top_1a_boxOk 10 ⟨3167, 3171, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_112 :
    top_1a_boxOk 10 ⟨3171, 3175, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_113 :
    top_1a_boxOk 10 ⟨3175, 3179, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_114 :
    top_1a_boxOk 10 ⟨3179, 3183, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_115 :
    top_1a_boxOk 10 ⟨3183, 3187, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_116 :
    top_1a_boxOk 10 ⟨3187, 3191, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_117 :
    top_1a_boxOk 10 ⟨3191, 3195, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_118 :
    top_1a_boxOk 10 ⟨3195, 3199, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_119 :
    top_1a_boxOk 10 ⟨3199, 3203, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_120 :
    top_1a_boxOk 10 ⟨3203, 3207, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_121 :
    top_1a_boxOk 10 ⟨3207, 3211, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_122 :
    top_1a_boxOk 10 ⟨3211, 3215, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_123 :
    top_1a_boxOk 10 ⟨3215, 3219, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_124 :
    top_1a_boxOk 10 ⟨3219, 3227, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_125 :
    top_1a_boxOk 10 ⟨3227, 3235, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_126 :
    top_1a_boxOk 10 ⟨3235, 3243, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_127 :
    top_1a_boxOk 10 ⟨3243, 3251, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_128 :
    top_1a_boxOk 10 ⟨3251, 3259, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_129 :
    top_1a_boxOk 10 ⟨3259, 3267, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_130 :
    top_1a_boxOk 10 ⟨3267, 3275, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_131 :
    top_1a_boxOk 10 ⟨3275, 3283, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_132 :
    top_1a_boxOk 10 ⟨3283, 3291, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_133 :
    top_1a_boxOk 10 ⟨3291, 3299, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_134 :
    top_1a_boxOk 10 ⟨3299, 3307, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_135 :
    top_1a_boxOk 10 ⟨3307, 3315, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_136 :
    top_1a_boxOk 10 ⟨3315, 3323, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_137 :
    top_1a_boxOk 10 ⟨3323, 3331, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_138 :
    top_1a_boxOk 10 ⟨3331, 3339, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_139 :
    top_1a_boxOk 10 ⟨3339, 3347, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_140 :
    top_1a_boxOk 10 ⟨3347, 3355, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_141 :
    top_1a_boxOk 10 ⟨3355, 3363, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_142 :
    top_1a_boxOk 10 ⟨3363, 3379, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_143 :
    top_1a_boxOk 10 ⟨3379, 3395, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_144 :
    top_1a_boxOk 10 ⟨3395, 3411, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_145 :
    top_1a_boxOk 10 ⟨3411, 3427, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_146 :
    top_1a_boxOk 10 ⟨3427, 3443, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_147 :
    top_1a_boxOk 10 ⟨3443, 3459, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_148 :
    top_1a_boxOk 10 ⟨3459, 3475, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_149 :
    top_1a_boxOk 10 ⟨3475, 3491, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_150 :
    top_1a_boxOk 10 ⟨3491, 3507, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_151 :
    top_1a_boxOk 10 ⟨3507, 3523, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_152 :
    top_1a_boxOk 10 ⟨3523, 3539, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_153 :
    top_1a_boxOk 10 ⟨3539, 3555, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_154 :
    top_1a_boxOk 10 ⟨3555, 3571, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_155 :
    top_1a_boxOk 10 ⟨3571, 3587, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_156 :
    top_1a_boxOk 10 ⟨3587, 3603, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_157 :
    top_1a_boxOk 10 ⟨3603, 3635, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_158 :
    top_1a_boxOk 10 ⟨3635, 3667, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_159 :
    top_1a_boxOk 10 ⟨3667, 3699, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_160 :
    top_1a_boxOk 10 ⟨3699, 3731, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_161 :
    top_1a_boxOk 10 ⟨3731, 3763, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_162 :
    top_1a_boxOk 10 ⟨3763, 3795, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_163 :
    top_1a_boxOk 10 ⟨3795, 3827, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_164 :
    top_1a_boxOk 10 ⟨3827, 3859, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_165 :
    top_1a_boxOk 10 ⟨3859, 3891, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_166 :
    top_1a_boxOk 10 ⟨3891, 3923, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_167 :
    top_1a_boxOk 10 ⟨3923, 3955, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_168 :
    top_1a_boxOk 10 ⟨3955, 3987, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_169 :
    top_1a_boxOk 10 ⟨3987, 4019, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_170 :
    top_1a_boxOk 10 ⟨4019, 4051, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_171 :
    top_1a_boxOk 10 ⟨4051, 4115, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_172 :
    top_1a_boxOk 10 ⟨4115, 4179, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_173 :
    top_1a_boxOk 10 ⟨4179, 4243, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_174 :
    top_1a_boxOk 10 ⟨4243, 4307, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_175 :
    top_1a_boxOk 10 ⟨4307, 4371, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_176 :
    top_1a_boxOk 10 ⟨4371, 4435, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_177 :
    top_1a_boxOk 10 ⟨4435, 4499, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_178 :
    top_1a_boxOk 10 ⟨4499, 4563, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_179 :
    top_1a_boxOk 10 ⟨4563, 4627, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_180 :
    top_1a_boxOk 10 ⟨4627, 4691, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_181 :
    top_1a_boxOk 10 ⟨4691, 4755, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_182 :
    top_1a_boxOk 10 ⟨4755, 4819, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_183 :
    top_1a_boxOk 10 ⟨4819, 4883, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_184 :
    top_1a_boxOk 10 ⟨4883, 5011, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_185 :
    top_1a_boxOk 10 ⟨5011, 5139, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_186 :
    top_1a_boxOk 10 ⟨5139, 5267, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_187 :
    top_1a_boxOk 10 ⟨5267, 5395, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_188 :
    top_1a_boxOk 10 ⟨5395, 5523, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_189 :
    top_1a_boxOk 10 ⟨5523, 5651, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_190 :
    top_1a_boxOk 10 ⟨5651, 5779, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_191 :
    top_1a_boxOk 10 ⟨5779, 5907, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_192 :
    top_1a_boxOk 10 ⟨5907, 6035, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_193 :
    top_1a_boxOk 10 ⟨6035, 6163, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_194 :
    top_1a_boxOk 10 ⟨6163, 6291, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_195 :
    top_1a_boxOk 10 ⟨6291, 6419, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_196 :
    top_1a_boxOk 10 ⟨6419, 6547, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_197 :
    top_1a_boxOk 10 ⟨6547, 6803, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_198 :
    top_1a_boxOk 10 ⟨6803, 7059, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_199 :
    top_1a_boxOk 10 ⟨7059, 7315, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_200 :
    top_1a_boxOk 10 ⟨7315, 7571, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_201 :
    top_1a_boxOk 10 ⟨7571, 7827, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_202 :
    top_1a_boxOk 10 ⟨7827, 8083, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_203 :
    top_1a_boxOk 10 ⟨8083, 8339, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_204 :
    top_1a_boxOk 10 ⟨8339, 8595, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_205 :
    top_1a_boxOk 10 ⟨8595, 8851, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_206 :
    top_1a_boxOk 10 ⟨8851, 9107, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_207 :
    top_1a_boxOk 10 ⟨9107, 9363, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_208 :
    top_1a_boxOk 10 ⟨9363, 9619, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_209 :
    top_1a_boxOk 10 ⟨9619, 10131, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_210 :
    top_1a_boxOk 10 ⟨10131, 10643, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_211 :
    top_1a_boxOk 10 ⟨10643, 11155, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_212 :
    top_1a_boxOk 10 ⟨11155, 11667, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_213 :
    top_1a_boxOk 10 ⟨11667, 12179, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_214 :
    top_1a_boxOk 10 ⟨12179, 12691, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_215 :
    top_1a_boxOk 10 ⟨12691, 13203, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_216 :
    top_1a_boxOk 10 ⟨13203, 13715, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_217 :
    top_1a_boxOk 10 ⟨13715, 14227, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_218 :
    top_1a_boxOk 10 ⟨14227, 14739, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_219 :
    top_1a_boxOk 10 ⟨14739, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1a_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      10 60 1
      2963 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      10 60 1
      11 1 (top_1a_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_59 <|
  hr
private theorem top_1a_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      10 60 1
      3203 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      10 60 1
      2963 256 (top_1a_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_119 <|
  hr
private theorem top_1a_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      10 60 1
      4627 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      10 60 1
      3203 256 (top_1a_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_179 <|
  hr
private theorem top_1a_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      10 60 1
      4627 256 top_1a_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1a_sp10_219 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_1a_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1a_m11 top_1a_m11Col top_1a_hsI
      10 60 1
      11 1 top_1a_sp10_boxes = true :=
  top_1a_sp10_ok_s0 <|
  top_1a_sp10_ok_s1 <|
  top_1a_sp10_ok_s2 <|
  top_1a_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
