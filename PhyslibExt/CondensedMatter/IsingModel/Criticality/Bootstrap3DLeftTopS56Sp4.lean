/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS56Core

/-!
# Single Spin Chunk 4 for `[0.51485, 0.51500] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS56` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS56_sp10_0 :
    ltS56_boxOk 10 ⟨2816, 2817, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_1 :
    ltS56_boxOk 10 ⟨2817, 2818, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_2 :
    ltS56_boxOk 10 ⟨2818, 2819, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_3 :
    ltS56_boxOk 10 ⟨2819, 2820, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_4 :
    ltS56_boxOk 10 ⟨2820, 2821, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_5 :
    ltS56_boxOk 10 ⟨2821, 2822, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_6 :
    ltS56_boxOk 10 ⟨2822, 2823, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_7 :
    ltS56_boxOk 10 ⟨2823, 2824, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_8 :
    ltS56_boxOk 10 ⟨2824, 2825, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_9 :
    ltS56_boxOk 10 ⟨2825, 2826, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_10 :
    ltS56_boxOk 10 ⟨2826, 2827, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_11 :
    ltS56_boxOk 10 ⟨2827, 2828, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_12 :
    ltS56_boxOk 10 ⟨2828, 2829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_13 :
    ltS56_boxOk 10 ⟨2829, 2830, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_14 :
    ltS56_boxOk 10 ⟨2830, 2831, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_15 :
    ltS56_boxOk 10 ⟨2831, 2832, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_16 :
    ltS56_boxOk 10 ⟨2832, 2833, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_17 :
    ltS56_boxOk 10 ⟨2833, 2834, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_18 :
    ltS56_boxOk 10 ⟨2834, 2835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_19 :
    ltS56_boxOk 10 ⟨2835, 2836, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_20 :
    ltS56_boxOk 10 ⟨2836, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_21 :
    ltS56_boxOk 10 ⟨2837, 2838, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_22 :
    ltS56_boxOk 10 ⟨2838, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_23 :
    ltS56_boxOk 10 ⟨2839, 2840, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_24 :
    ltS56_boxOk 10 ⟨2840, 2841, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_25 :
    ltS56_boxOk 10 ⟨2841, 2842, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_26 :
    ltS56_boxOk 10 ⟨2842, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_27 :
    ltS56_boxOk 10 ⟨2843, 2844, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_28 :
    ltS56_boxOk 10 ⟨2844, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_29 :
    ltS56_boxOk 10 ⟨2845, 2846, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_30 :
    ltS56_boxOk 10 ⟨2846, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_31 :
    ltS56_boxOk 10 ⟨2847, 2849, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_32 :
    ltS56_boxOk 10 ⟨2849, 2851, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_33 :
    ltS56_boxOk 10 ⟨2851, 2853, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_34 :
    ltS56_boxOk 10 ⟨2853, 2855, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_35 :
    ltS56_boxOk 10 ⟨2855, 2857, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_36 :
    ltS56_boxOk 10 ⟨2857, 2859, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_37 :
    ltS56_boxOk 10 ⟨2859, 2861, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_38 :
    ltS56_boxOk 10 ⟨2861, 2863, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_39 :
    ltS56_boxOk 10 ⟨2863, 2865, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_40 :
    ltS56_boxOk 10 ⟨2865, 2867, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_41 :
    ltS56_boxOk 10 ⟨2867, 2869, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_42 :
    ltS56_boxOk 10 ⟨2869, 2871, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_43 :
    ltS56_boxOk 10 ⟨2871, 2873, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_44 :
    ltS56_boxOk 10 ⟨2873, 2875, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_45 :
    ltS56_boxOk 10 ⟨2875, 2877, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_46 :
    ltS56_boxOk 10 ⟨2877, 2879, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_47 :
    ltS56_boxOk 10 ⟨2879, 2881, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_48 :
    ltS56_boxOk 10 ⟨2881, 2883, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_49 :
    ltS56_boxOk 10 ⟨2883, 2885, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_50 :
    ltS56_boxOk 10 ⟨2885, 2887, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_51 :
    ltS56_boxOk 10 ⟨2887, 2889, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_52 :
    ltS56_boxOk 10 ⟨2889, 2891, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_53 :
    ltS56_boxOk 10 ⟨2891, 2893, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_54 :
    ltS56_boxOk 10 ⟨2893, 2895, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_55 :
    ltS56_boxOk 10 ⟨2895, 2897, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_56 :
    ltS56_boxOk 10 ⟨2897, 2899, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_57 :
    ltS56_boxOk 10 ⟨2899, 2901, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_58 :
    ltS56_boxOk 10 ⟨2901, 2903, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_59 :
    ltS56_boxOk 10 ⟨2903, 2905, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_60 :
    ltS56_boxOk 10 ⟨2905, 2907, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_61 :
    ltS56_boxOk 10 ⟨2907, 2909, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_62 :
    ltS56_boxOk 10 ⟨2909, 2911, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_63 :
    ltS56_boxOk 10 ⟨2911, 2913, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_64 :
    ltS56_boxOk 10 ⟨2913, 2915, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_65 :
    ltS56_boxOk 10 ⟨2915, 2917, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_66 :
    ltS56_boxOk 10 ⟨2917, 2919, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_67 :
    ltS56_boxOk 10 ⟨2919, 2921, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_68 :
    ltS56_boxOk 10 ⟨2921, 2923, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_69 :
    ltS56_boxOk 10 ⟨2923, 2925, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_70 :
    ltS56_boxOk 10 ⟨2925, 2927, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_71 :
    ltS56_boxOk 10 ⟨2927, 2929, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_72 :
    ltS56_boxOk 10 ⟨2929, 2931, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_73 :
    ltS56_boxOk 10 ⟨2931, 2933, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_74 :
    ltS56_boxOk 10 ⟨2933, 2935, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_75 :
    ltS56_boxOk 10 ⟨2935, 2937, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_76 :
    ltS56_boxOk 10 ⟨2937, 2939, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_77 :
    ltS56_boxOk 10 ⟨2939, 2941, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_78 :
    ltS56_boxOk 10 ⟨2941, 2943, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_79 :
    ltS56_boxOk 10 ⟨2943, 2945, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_80 :
    ltS56_boxOk 10 ⟨2945, 2947, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_81 :
    ltS56_boxOk 10 ⟨2947, 2949, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_82 :
    ltS56_boxOk 10 ⟨2949, 2951, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_83 :
    ltS56_boxOk 10 ⟨2951, 2953, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_84 :
    ltS56_boxOk 10 ⟨2953, 2955, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_85 :
    ltS56_boxOk 10 ⟨2955, 2957, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_86 :
    ltS56_boxOk 10 ⟨2957, 2959, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_87 :
    ltS56_boxOk 10 ⟨2959, 2961, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_88 :
    ltS56_boxOk 10 ⟨2961, 2963, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_89 :
    ltS56_boxOk 10 ⟨2963, 2965, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_90 :
    ltS56_boxOk 10 ⟨2965, 2967, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_91 :
    ltS56_boxOk 10 ⟨2967, 2969, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_92 :
    ltS56_boxOk 10 ⟨2969, 2971, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_93 :
    ltS56_boxOk 10 ⟨2971, 2973, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_94 :
    ltS56_boxOk 10 ⟨2973, 2975, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_95 :
    ltS56_boxOk 10 ⟨2975, 2977, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_96 :
    ltS56_boxOk 10 ⟨2977, 2979, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_97 :
    ltS56_boxOk 10 ⟨2979, 2981, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_98 :
    ltS56_boxOk 10 ⟨2981, 2983, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_99 :
    ltS56_boxOk 10 ⟨2983, 2985, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_100 :
    ltS56_boxOk 10 ⟨2985, 2987, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_101 :
    ltS56_boxOk 10 ⟨2987, 2989, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_102 :
    ltS56_boxOk 10 ⟨2989, 2991, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_103 :
    ltS56_boxOk 10 ⟨2991, 2993, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_104 :
    ltS56_boxOk 10 ⟨2993, 2995, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_105 :
    ltS56_boxOk 10 ⟨2995, 2997, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_106 :
    ltS56_boxOk 10 ⟨2997, 2999, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_107 :
    ltS56_boxOk 10 ⟨2999, 3001, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_108 :
    ltS56_boxOk 10 ⟨3001, 3003, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_109 :
    ltS56_boxOk 10 ⟨3003, 3005, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_110 :
    ltS56_boxOk 10 ⟨3005, 3007, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_111 :
    ltS56_boxOk 10 ⟨3007, 3009, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_112 :
    ltS56_boxOk 10 ⟨3009, 3011, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_113 :
    ltS56_boxOk 10 ⟨3011, 3013, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_114 :
    ltS56_boxOk 10 ⟨3013, 3015, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_115 :
    ltS56_boxOk 10 ⟨3015, 3017, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_116 :
    ltS56_boxOk 10 ⟨3017, 3019, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_117 :
    ltS56_boxOk 10 ⟨3019, 3021, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_118 :
    ltS56_boxOk 10 ⟨3021, 3023, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_119 :
    ltS56_boxOk 10 ⟨3023, 3025, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_120 :
    ltS56_boxOk 10 ⟨3025, 3027, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_121 :
    ltS56_boxOk 10 ⟨3027, 3029, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_122 :
    ltS56_boxOk 10 ⟨3029, 3033, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_123 :
    ltS56_boxOk 10 ⟨3033, 3037, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_124 :
    ltS56_boxOk 10 ⟨3037, 3041, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_125 :
    ltS56_boxOk 10 ⟨3041, 3045, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_126 :
    ltS56_boxOk 10 ⟨3045, 3049, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_127 :
    ltS56_boxOk 10 ⟨3049, 3053, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_128 :
    ltS56_boxOk 10 ⟨3053, 3057, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_129 :
    ltS56_boxOk 10 ⟨3057, 3061, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_130 :
    ltS56_boxOk 10 ⟨3061, 3065, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_131 :
    ltS56_boxOk 10 ⟨3065, 3069, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_132 :
    ltS56_boxOk 10 ⟨3069, 3073, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_133 :
    ltS56_boxOk 10 ⟨3073, 3077, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_134 :
    ltS56_boxOk 10 ⟨3077, 3081, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_135 :
    ltS56_boxOk 10 ⟨3081, 3085, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_136 :
    ltS56_boxOk 10 ⟨3085, 3089, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_137 :
    ltS56_boxOk 10 ⟨3089, 3093, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_138 :
    ltS56_boxOk 10 ⟨3093, 3097, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_139 :
    ltS56_boxOk 10 ⟨3097, 3101, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_140 :
    ltS56_boxOk 10 ⟨3101, 3105, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_141 :
    ltS56_boxOk 10 ⟨3105, 3109, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_142 :
    ltS56_boxOk 10 ⟨3109, 3113, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_143 :
    ltS56_boxOk 10 ⟨3113, 3117, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_144 :
    ltS56_boxOk 10 ⟨3117, 3121, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_145 :
    ltS56_boxOk 10 ⟨3121, 3125, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_146 :
    ltS56_boxOk 10 ⟨3125, 3129, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_147 :
    ltS56_boxOk 10 ⟨3129, 3137, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_148 :
    ltS56_boxOk 10 ⟨3137, 3145, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_149 :
    ltS56_boxOk 10 ⟨3145, 3153, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_150 :
    ltS56_boxOk 10 ⟨3153, 3161, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_151 :
    ltS56_boxOk 10 ⟨3161, 3169, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_152 :
    ltS56_boxOk 10 ⟨3169, 3177, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_153 :
    ltS56_boxOk 10 ⟨3177, 3185, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_154 :
    ltS56_boxOk 10 ⟨3185, 3193, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_155 :
    ltS56_boxOk 10 ⟨3193, 3201, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_156 :
    ltS56_boxOk 10 ⟨3201, 3209, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_157 :
    ltS56_boxOk 10 ⟨3209, 3217, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_158 :
    ltS56_boxOk 10 ⟨3217, 3225, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_159 :
    ltS56_boxOk 10 ⟨3225, 3233, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_160 :
    ltS56_boxOk 10 ⟨3233, 3241, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_161 :
    ltS56_boxOk 10 ⟨3241, 3249, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_162 :
    ltS56_boxOk 10 ⟨3249, 3257, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_163 :
    ltS56_boxOk 10 ⟨3257, 3265, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_164 :
    ltS56_boxOk 10 ⟨3265, 3273, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_165 :
    ltS56_boxOk 10 ⟨3273, 3281, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_166 :
    ltS56_boxOk 10 ⟨3281, 3297, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_167 :
    ltS56_boxOk 10 ⟨3297, 3313, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_168 :
    ltS56_boxOk 10 ⟨3313, 3329, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_169 :
    ltS56_boxOk 10 ⟨3329, 3345, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_170 :
    ltS56_boxOk 10 ⟨3345, 3361, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_171 :
    ltS56_boxOk 10 ⟨3361, 3377, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_172 :
    ltS56_boxOk 10 ⟨3377, 3393, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_173 :
    ltS56_boxOk 10 ⟨3393, 3409, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_174 :
    ltS56_boxOk 10 ⟨3409, 3425, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_175 :
    ltS56_boxOk 10 ⟨3425, 3441, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_176 :
    ltS56_boxOk 10 ⟨3441, 3457, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_177 :
    ltS56_boxOk 10 ⟨3457, 3473, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_178 :
    ltS56_boxOk 10 ⟨3473, 3489, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_179 :
    ltS56_boxOk 10 ⟨3489, 3505, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_180 :
    ltS56_boxOk 10 ⟨3505, 3521, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_181 :
    ltS56_boxOk 10 ⟨3521, 3537, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_182 :
    ltS56_boxOk 10 ⟨3537, 3569, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_183 :
    ltS56_boxOk 10 ⟨3569, 3601, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_184 :
    ltS56_boxOk 10 ⟨3601, 3633, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_185 :
    ltS56_boxOk 10 ⟨3633, 3665, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_186 :
    ltS56_boxOk 10 ⟨3665, 3697, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_187 :
    ltS56_boxOk 10 ⟨3697, 3729, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_188 :
    ltS56_boxOk 10 ⟨3729, 3761, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_189 :
    ltS56_boxOk 10 ⟨3761, 3793, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_190 :
    ltS56_boxOk 10 ⟨3793, 3825, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_191 :
    ltS56_boxOk 10 ⟨3825, 3857, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_192 :
    ltS56_boxOk 10 ⟨3857, 3889, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_193 :
    ltS56_boxOk 10 ⟨3889, 3921, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_194 :
    ltS56_boxOk 10 ⟨3921, 3953, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_195 :
    ltS56_boxOk 10 ⟨3953, 3985, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_196 :
    ltS56_boxOk 10 ⟨3985, 4049, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_197 :
    ltS56_boxOk 10 ⟨4049, 4113, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_198 :
    ltS56_boxOk 10 ⟨4113, 4177, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_199 :
    ltS56_boxOk 10 ⟨4177, 4241, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_200 :
    ltS56_boxOk 10 ⟨4241, 4305, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_201 :
    ltS56_boxOk 10 ⟨4305, 4369, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_202 :
    ltS56_boxOk 10 ⟨4369, 4433, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_203 :
    ltS56_boxOk 10 ⟨4433, 4497, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_204 :
    ltS56_boxOk 10 ⟨4497, 4561, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_205 :
    ltS56_boxOk 10 ⟨4561, 4625, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_206 :
    ltS56_boxOk 10 ⟨4625, 4689, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_207 :
    ltS56_boxOk 10 ⟨4689, 4753, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_208 :
    ltS56_boxOk 10 ⟨4753, 4881, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_209 :
    ltS56_boxOk 10 ⟨4881, 5009, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_210 :
    ltS56_boxOk 10 ⟨5009, 5137, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_211 :
    ltS56_boxOk 10 ⟨5137, 5265, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_212 :
    ltS56_boxOk 10 ⟨5265, 5393, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_213 :
    ltS56_boxOk 10 ⟨5393, 5521, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_214 :
    ltS56_boxOk 10 ⟨5521, 5649, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_215 :
    ltS56_boxOk 10 ⟨5649, 5777, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_216 :
    ltS56_boxOk 10 ⟨5777, 5905, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_217 :
    ltS56_boxOk 10 ⟨5905, 6033, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_218 :
    ltS56_boxOk 10 ⟨6033, 6161, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_219 :
    ltS56_boxOk 10 ⟨6161, 6289, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_220 :
    ltS56_boxOk 10 ⟨6289, 6545, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_221 :
    ltS56_boxOk 10 ⟨6545, 6801, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_222 :
    ltS56_boxOk 10 ⟨6801, 7057, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_223 :
    ltS56_boxOk 10 ⟨7057, 7313, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_224 :
    ltS56_boxOk 10 ⟨7313, 7569, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_225 :
    ltS56_boxOk 10 ⟨7569, 7825, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_226 :
    ltS56_boxOk 10 ⟨7825, 8081, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_227 :
    ltS56_boxOk 10 ⟨8081, 8337, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_228 :
    ltS56_boxOk 10 ⟨8337, 8593, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_229 :
    ltS56_boxOk 10 ⟨8593, 8849, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_230 :
    ltS56_boxOk 10 ⟨8849, 9105, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_231 :
    ltS56_boxOk 10 ⟨9105, 9617, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_232 :
    ltS56_boxOk 10 ⟨9617, 10129, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_233 :
    ltS56_boxOk 10 ⟨10129, 10641, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_234 :
    ltS56_boxOk 10 ⟨10641, 11153, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_235 :
    ltS56_boxOk 10 ⟨11153, 11665, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_236 :
    ltS56_boxOk 10 ⟨11665, 12177, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_237 :
    ltS56_boxOk 10 ⟨12177, 12689, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_238 :
    ltS56_boxOk 10 ⟨12689, 13201, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_239 :
    ltS56_boxOk 10 ⟨13201, 13713, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_240 :
    ltS56_boxOk 10 ⟨13713, 14225, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_241 :
    ltS56_boxOk 10 ⟨14225, 14737, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_242 :
    ltS56_boxOk 10 ⟨14737, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp10_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      10 60 1
      2905 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      10 60 1
      11 1 (ltS56_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_59 <|
  hr
private theorem ltS56_sp10_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      10 60 1
      3025 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      10 60 1
      2905 256 (ltS56_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_119 <|
  hr
private theorem ltS56_sp10_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      10 60 1
      3505 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      10 60 1
      3025 256 (ltS56_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_179 <|
  hr
private theorem ltS56_sp10_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      10 60 1
      13713 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      10 60 1
      3505 256 (ltS56_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_239 <|
  hr
private theorem ltS56_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      10 60 1
      13713 256 ltS56_sp10_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp10_242 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS56_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      10 60 1
      11 1 ltS56_sp10_boxes = true :=
  ltS56_sp10_ok_s0 <|
  ltS56_sp10_ok_s1 <|
  ltS56_sp10_ok_s2 <|
  ltS56_sp10_ok_s3 <|
  ltS56_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
