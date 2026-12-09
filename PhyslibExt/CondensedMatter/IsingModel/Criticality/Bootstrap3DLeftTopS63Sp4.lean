/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS63Core

/-!
# Single Spin Chunk 4 for `[0.51590, 0.51620] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS63` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS63_sp10_0 :
    ltS63_boxOk 10 ⟨1408, 1409, 128, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_1 :
    ltS63_boxOk 10 ⟨2818, 2819, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_2 :
    ltS63_boxOk 10 ⟨2819, 2820, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_3 :
    ltS63_boxOk 10 ⟨2820, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_4 :
    ltS63_boxOk 10 ⟨2821, 2822, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_5 :
    ltS63_boxOk 10 ⟨2822, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_6 :
    ltS63_boxOk 10 ⟨2823, 2824, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_7 :
    ltS63_boxOk 10 ⟨2824, 2825, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_8 :
    ltS63_boxOk 10 ⟨2825, 2826, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_9 :
    ltS63_boxOk 10 ⟨2826, 2827, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_10 :
    ltS63_boxOk 10 ⟨2827, 2828, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_11 :
    ltS63_boxOk 10 ⟨2828, 2829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_12 :
    ltS63_boxOk 10 ⟨2829, 2830, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_13 :
    ltS63_boxOk 10 ⟨2830, 2831, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_14 :
    ltS63_boxOk 10 ⟨2831, 2832, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_15 :
    ltS63_boxOk 10 ⟨2832, 2833, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_16 :
    ltS63_boxOk 10 ⟨2833, 2834, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_17 :
    ltS63_boxOk 10 ⟨2834, 2835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_18 :
    ltS63_boxOk 10 ⟨2835, 2836, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_19 :
    ltS63_boxOk 10 ⟨2836, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_20 :
    ltS63_boxOk 10 ⟨2837, 2838, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_21 :
    ltS63_boxOk 10 ⟨2838, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_22 :
    ltS63_boxOk 10 ⟨2839, 2840, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_23 :
    ltS63_boxOk 10 ⟨2840, 2841, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_24 :
    ltS63_boxOk 10 ⟨2841, 2842, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_25 :
    ltS63_boxOk 10 ⟨2842, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_26 :
    ltS63_boxOk 10 ⟨2843, 2844, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_27 :
    ltS63_boxOk 10 ⟨2844, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_28 :
    ltS63_boxOk 10 ⟨2845, 2846, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_29 :
    ltS63_boxOk 10 ⟨2846, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_30 :
    ltS63_boxOk 10 ⟨2847, 2848, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_31 :
    ltS63_boxOk 10 ⟨2848, 2849, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_32 :
    ltS63_boxOk 10 ⟨2849, 2851, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_33 :
    ltS63_boxOk 10 ⟨2851, 2853, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_34 :
    ltS63_boxOk 10 ⟨2853, 2855, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_35 :
    ltS63_boxOk 10 ⟨2855, 2857, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_36 :
    ltS63_boxOk 10 ⟨2857, 2859, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_37 :
    ltS63_boxOk 10 ⟨2859, 2861, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_38 :
    ltS63_boxOk 10 ⟨2861, 2863, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_39 :
    ltS63_boxOk 10 ⟨2863, 2865, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_40 :
    ltS63_boxOk 10 ⟨2865, 2867, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_41 :
    ltS63_boxOk 10 ⟨2867, 2869, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_42 :
    ltS63_boxOk 10 ⟨2869, 2871, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_43 :
    ltS63_boxOk 10 ⟨2871, 2873, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_44 :
    ltS63_boxOk 10 ⟨2873, 2875, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_45 :
    ltS63_boxOk 10 ⟨2875, 2877, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_46 :
    ltS63_boxOk 10 ⟨2877, 2879, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_47 :
    ltS63_boxOk 10 ⟨2879, 2881, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_48 :
    ltS63_boxOk 10 ⟨2881, 2883, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_49 :
    ltS63_boxOk 10 ⟨2883, 2885, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_50 :
    ltS63_boxOk 10 ⟨2885, 2887, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_51 :
    ltS63_boxOk 10 ⟨2887, 2889, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_52 :
    ltS63_boxOk 10 ⟨2889, 2891, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_53 :
    ltS63_boxOk 10 ⟨2891, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_54 :
    ltS63_boxOk 10 ⟨2893, 2895, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_55 :
    ltS63_boxOk 10 ⟨2895, 2897, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_56 :
    ltS63_boxOk 10 ⟨2897, 2899, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_57 :
    ltS63_boxOk 10 ⟨2899, 2901, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_58 :
    ltS63_boxOk 10 ⟨2901, 2905, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_59 :
    ltS63_boxOk 10 ⟨2905, 2909, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_60 :
    ltS63_boxOk 10 ⟨2909, 2913, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_61 :
    ltS63_boxOk 10 ⟨2913, 2917, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_62 :
    ltS63_boxOk 10 ⟨2917, 2921, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_63 :
    ltS63_boxOk 10 ⟨2921, 2925, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_64 :
    ltS63_boxOk 10 ⟨2925, 2929, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_65 :
    ltS63_boxOk 10 ⟨2929, 2933, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_66 :
    ltS63_boxOk 10 ⟨2933, 2937, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_67 :
    ltS63_boxOk 10 ⟨2937, 2941, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_68 :
    ltS63_boxOk 10 ⟨2941, 2945, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_69 :
    ltS63_boxOk 10 ⟨2945, 2949, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_70 :
    ltS63_boxOk 10 ⟨2949, 2953, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_71 :
    ltS63_boxOk 10 ⟨2953, 2957, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_72 :
    ltS63_boxOk 10 ⟨2957, 2961, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_73 :
    ltS63_boxOk 10 ⟨2961, 2965, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_74 :
    ltS63_boxOk 10 ⟨2965, 2969, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_75 :
    ltS63_boxOk 10 ⟨2969, 2973, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_76 :
    ltS63_boxOk 10 ⟨2973, 2977, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_77 :
    ltS63_boxOk 10 ⟨2977, 2981, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_78 :
    ltS63_boxOk 10 ⟨2981, 2985, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_79 :
    ltS63_boxOk 10 ⟨2985, 2989, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_80 :
    ltS63_boxOk 10 ⟨2989, 2993, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_81 :
    ltS63_boxOk 10 ⟨2993, 2997, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_82 :
    ltS63_boxOk 10 ⟨2997, 3001, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_83 :
    ltS63_boxOk 10 ⟨3001, 3005, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_84 :
    ltS63_boxOk 10 ⟨3005, 3009, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_85 :
    ltS63_boxOk 10 ⟨3009, 3013, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_86 :
    ltS63_boxOk 10 ⟨3013, 3017, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_87 :
    ltS63_boxOk 10 ⟨3017, 3021, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_88 :
    ltS63_boxOk 10 ⟨3021, 3025, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_89 :
    ltS63_boxOk 10 ⟨3025, 3029, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_90 :
    ltS63_boxOk 10 ⟨3029, 3033, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_91 :
    ltS63_boxOk 10 ⟨3033, 3037, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_92 :
    ltS63_boxOk 10 ⟨3037, 3041, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_93 :
    ltS63_boxOk 10 ⟨3041, 3045, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_94 :
    ltS63_boxOk 10 ⟨3045, 3049, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_95 :
    ltS63_boxOk 10 ⟨3049, 3053, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_96 :
    ltS63_boxOk 10 ⟨3053, 3057, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_97 :
    ltS63_boxOk 10 ⟨3057, 3061, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_98 :
    ltS63_boxOk 10 ⟨3061, 3065, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_99 :
    ltS63_boxOk 10 ⟨3065, 3069, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_100 :
    ltS63_boxOk 10 ⟨3069, 3073, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_101 :
    ltS63_boxOk 10 ⟨3073, 3077, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_102 :
    ltS63_boxOk 10 ⟨3077, 3081, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_103 :
    ltS63_boxOk 10 ⟨3081, 3085, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_104 :
    ltS63_boxOk 10 ⟨3085, 3089, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_105 :
    ltS63_boxOk 10 ⟨3089, 3093, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_106 :
    ltS63_boxOk 10 ⟨3093, 3097, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_107 :
    ltS63_boxOk 10 ⟨3097, 3101, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_108 :
    ltS63_boxOk 10 ⟨3101, 3105, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_109 :
    ltS63_boxOk 10 ⟨3105, 3109, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_110 :
    ltS63_boxOk 10 ⟨3109, 3113, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_111 :
    ltS63_boxOk 10 ⟨3113, 3117, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_112 :
    ltS63_boxOk 10 ⟨3117, 3121, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_113 :
    ltS63_boxOk 10 ⟨3121, 3125, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_114 :
    ltS63_boxOk 10 ⟨3125, 3129, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_115 :
    ltS63_boxOk 10 ⟨3129, 3133, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_116 :
    ltS63_boxOk 10 ⟨3133, 3137, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_117 :
    ltS63_boxOk 10 ⟨3137, 3141, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_118 :
    ltS63_boxOk 10 ⟨3141, 3145, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_119 :
    ltS63_boxOk 10 ⟨3145, 3149, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_120 :
    ltS63_boxOk 10 ⟨3149, 3153, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_121 :
    ltS63_boxOk 10 ⟨3153, 3157, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_122 :
    ltS63_boxOk 10 ⟨3157, 3161, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_123 :
    ltS63_boxOk 10 ⟨3161, 3165, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_124 :
    ltS63_boxOk 10 ⟨3165, 3169, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_125 :
    ltS63_boxOk 10 ⟨3169, 3173, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_126 :
    ltS63_boxOk 10 ⟨3173, 3181, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_127 :
    ltS63_boxOk 10 ⟨3181, 3189, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_128 :
    ltS63_boxOk 10 ⟨3189, 3197, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_129 :
    ltS63_boxOk 10 ⟨3197, 3205, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_130 :
    ltS63_boxOk 10 ⟨3205, 3213, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_131 :
    ltS63_boxOk 10 ⟨3213, 3221, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_132 :
    ltS63_boxOk 10 ⟨3221, 3229, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_133 :
    ltS63_boxOk 10 ⟨3229, 3237, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_134 :
    ltS63_boxOk 10 ⟨3237, 3245, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_135 :
    ltS63_boxOk 10 ⟨3245, 3253, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_136 :
    ltS63_boxOk 10 ⟨3253, 3261, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_137 :
    ltS63_boxOk 10 ⟨3261, 3269, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_138 :
    ltS63_boxOk 10 ⟨3269, 3277, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_139 :
    ltS63_boxOk 10 ⟨3277, 3285, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_140 :
    ltS63_boxOk 10 ⟨3285, 3293, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_141 :
    ltS63_boxOk 10 ⟨3293, 3301, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_142 :
    ltS63_boxOk 10 ⟨3301, 3309, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_143 :
    ltS63_boxOk 10 ⟨3309, 3317, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_144 :
    ltS63_boxOk 10 ⟨3317, 3325, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_145 :
    ltS63_boxOk 10 ⟨3325, 3333, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_146 :
    ltS63_boxOk 10 ⟨3333, 3349, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_147 :
    ltS63_boxOk 10 ⟨3349, 3365, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_148 :
    ltS63_boxOk 10 ⟨3365, 3381, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_149 :
    ltS63_boxOk 10 ⟨3381, 3397, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_150 :
    ltS63_boxOk 10 ⟨3397, 3413, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_151 :
    ltS63_boxOk 10 ⟨3413, 3429, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_152 :
    ltS63_boxOk 10 ⟨3429, 3445, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_153 :
    ltS63_boxOk 10 ⟨3445, 3461, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_154 :
    ltS63_boxOk 10 ⟨3461, 3477, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_155 :
    ltS63_boxOk 10 ⟨3477, 3493, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_156 :
    ltS63_boxOk 10 ⟨3493, 3509, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_157 :
    ltS63_boxOk 10 ⟨3509, 3525, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_158 :
    ltS63_boxOk 10 ⟨3525, 3541, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_159 :
    ltS63_boxOk 10 ⟨3541, 3557, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_160 :
    ltS63_boxOk 10 ⟨3557, 3573, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_161 :
    ltS63_boxOk 10 ⟨3573, 3589, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_162 :
    ltS63_boxOk 10 ⟨3589, 3605, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_163 :
    ltS63_boxOk 10 ⟨3605, 3637, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_164 :
    ltS63_boxOk 10 ⟨3637, 3669, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_165 :
    ltS63_boxOk 10 ⟨3669, 3701, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_166 :
    ltS63_boxOk 10 ⟨3701, 3733, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_167 :
    ltS63_boxOk 10 ⟨3733, 3765, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_168 :
    ltS63_boxOk 10 ⟨3765, 3797, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_169 :
    ltS63_boxOk 10 ⟨3797, 3829, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_170 :
    ltS63_boxOk 10 ⟨3829, 3861, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_171 :
    ltS63_boxOk 10 ⟨3861, 3893, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_172 :
    ltS63_boxOk 10 ⟨3893, 3925, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_173 :
    ltS63_boxOk 10 ⟨3925, 3957, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_174 :
    ltS63_boxOk 10 ⟨3957, 3989, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_175 :
    ltS63_boxOk 10 ⟨3989, 4021, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_176 :
    ltS63_boxOk 10 ⟨4021, 4053, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_177 :
    ltS63_boxOk 10 ⟨4053, 4085, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_178 :
    ltS63_boxOk 10 ⟨4085, 4117, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_179 :
    ltS63_boxOk 10 ⟨4117, 4181, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_180 :
    ltS63_boxOk 10 ⟨4181, 4245, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_181 :
    ltS63_boxOk 10 ⟨4245, 4309, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_182 :
    ltS63_boxOk 10 ⟨4309, 4373, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_183 :
    ltS63_boxOk 10 ⟨4373, 4437, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_184 :
    ltS63_boxOk 10 ⟨4437, 4501, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_185 :
    ltS63_boxOk 10 ⟨4501, 4565, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_186 :
    ltS63_boxOk 10 ⟨4565, 4629, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_187 :
    ltS63_boxOk 10 ⟨4629, 4693, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_188 :
    ltS63_boxOk 10 ⟨4693, 4757, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_189 :
    ltS63_boxOk 10 ⟨4757, 4821, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_190 :
    ltS63_boxOk 10 ⟨4821, 4885, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_191 :
    ltS63_boxOk 10 ⟨4885, 4949, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_192 :
    ltS63_boxOk 10 ⟨4949, 5013, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_193 :
    ltS63_boxOk 10 ⟨5013, 5077, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_194 :
    ltS63_boxOk 10 ⟨5077, 5205, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_195 :
    ltS63_boxOk 10 ⟨5205, 5333, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_196 :
    ltS63_boxOk 10 ⟨5333, 5461, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_197 :
    ltS63_boxOk 10 ⟨5461, 5589, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_198 :
    ltS63_boxOk 10 ⟨5589, 5717, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_199 :
    ltS63_boxOk 10 ⟨5717, 5845, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_200 :
    ltS63_boxOk 10 ⟨5845, 5973, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_201 :
    ltS63_boxOk 10 ⟨5973, 6101, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_202 :
    ltS63_boxOk 10 ⟨6101, 6229, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_203 :
    ltS63_boxOk 10 ⟨6229, 6357, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_204 :
    ltS63_boxOk 10 ⟨6357, 6485, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_205 :
    ltS63_boxOk 10 ⟨6485, 6613, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_206 :
    ltS63_boxOk 10 ⟨6613, 6741, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_207 :
    ltS63_boxOk 10 ⟨6741, 6869, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_208 :
    ltS63_boxOk 10 ⟨6869, 7125, 256, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_209 :
    ltS63_boxOk 10 ⟨7125, 7381, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_210 :
    ltS63_boxOk 10 ⟨7381, 7637, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_211 :
    ltS63_boxOk 10 ⟨7637, 7893, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_212 :
    ltS63_boxOk 10 ⟨7893, 8149, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_213 :
    ltS63_boxOk 10 ⟨8149, 8405, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_214 :
    ltS63_boxOk 10 ⟨8405, 8661, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_215 :
    ltS63_boxOk 10 ⟨8661, 8917, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_216 :
    ltS63_boxOk 10 ⟨8917, 9173, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_217 :
    ltS63_boxOk 10 ⟨9173, 9429, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_218 :
    ltS63_boxOk 10 ⟨9429, 9685, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_219 :
    ltS63_boxOk 10 ⟨9685, 9941, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_220 :
    ltS63_boxOk 10 ⟨9941, 10197, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_221 :
    ltS63_boxOk 10 ⟨10197, 10709, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_222 :
    ltS63_boxOk 10 ⟨10709, 11221, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_223 :
    ltS63_boxOk 10 ⟨11221, 11733, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_224 :
    ltS63_boxOk 10 ⟨11733, 12245, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_225 :
    ltS63_boxOk 10 ⟨12245, 12757, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_226 :
    ltS63_boxOk 10 ⟨12757, 13269, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_227 :
    ltS63_boxOk 10 ⟨13269, 13781, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_228 :
    ltS63_boxOk 10 ⟨13781, 14293, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_229 :
    ltS63_boxOk 10 ⟨14293, 14805, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_230 :
    ltS63_boxOk 10 ⟨14805, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp10_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      10 60 1
      2909 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      10 60 1
      11 1 (ltS63_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_59 <|
  hr
private theorem ltS63_sp10_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      10 60 1
      3149 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      10 60 1
      2909 256 (ltS63_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_119 <|
  hr
private theorem ltS63_sp10_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      10 60 1
      4181 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      10 60 1
      3149 256 (ltS63_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_179 <|
  hr
private theorem ltS63_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      10 60 1
      4181 256 ltS63_sp10_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp10_230 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS63_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      10 60 1
      11 1 ltS63_sp10_boxes = true :=
  ltS63_sp10_ok_s0 <|
  ltS63_sp10_ok_s1 <|
  ltS63_sp10_ok_s2 <|
  ltS63_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
