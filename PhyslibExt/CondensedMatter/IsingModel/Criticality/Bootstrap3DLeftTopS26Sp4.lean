/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS26Core

/-!
# Single Spin Chunk 4 for `[0.505325, 0.505550] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS26` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS26_sp10_0 :
    ltS26_boxOk 10 ⟨5632, 5633, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_1 :
    ltS26_boxOk 10 ⟨5633, 5634, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_2 :
    ltS26_boxOk 10 ⟨5634, 5635, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_3 :
    ltS26_boxOk 10 ⟨5635, 5636, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_4 :
    ltS26_boxOk 10 ⟨5636, 5637, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_5 :
    ltS26_boxOk 10 ⟨5637, 5638, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_6 :
    ltS26_boxOk 10 ⟨5638, 5639, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_7 :
    ltS26_boxOk 10 ⟨5639, 5640, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_8 :
    ltS26_boxOk 10 ⟨5640, 5641, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_9 :
    ltS26_boxOk 10 ⟨5641, 5642, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_10 :
    ltS26_boxOk 10 ⟨5642, 5643, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_11 :
    ltS26_boxOk 10 ⟨5643, 5644, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_12 :
    ltS26_boxOk 10 ⟨5644, 5645, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_13 :
    ltS26_boxOk 10 ⟨5645, 5646, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_14 :
    ltS26_boxOk 10 ⟨5646, 5647, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_15 :
    ltS26_boxOk 10 ⟨5647, 5648, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_16 :
    ltS26_boxOk 10 ⟨5648, 5649, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_17 :
    ltS26_boxOk 10 ⟨5649, 5650, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_18 :
    ltS26_boxOk 10 ⟨5650, 5651, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_19 :
    ltS26_boxOk 10 ⟨5651, 5652, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_20 :
    ltS26_boxOk 10 ⟨5652, 5653, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_21 :
    ltS26_boxOk 10 ⟨5653, 5654, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_22 :
    ltS26_boxOk 10 ⟨5654, 5655, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_23 :
    ltS26_boxOk 10 ⟨5655, 5656, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_24 :
    ltS26_boxOk 10 ⟨5656, 5657, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_25 :
    ltS26_boxOk 10 ⟨5657, 5658, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_26 :
    ltS26_boxOk 10 ⟨5658, 5659, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_27 :
    ltS26_boxOk 10 ⟨5659, 5660, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_28 :
    ltS26_boxOk 10 ⟨5660, 5661, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_29 :
    ltS26_boxOk 10 ⟨5661, 5662, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_30 :
    ltS26_boxOk 10 ⟨2831, 2832, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_31 :
    ltS26_boxOk 10 ⟨2832, 2833, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_32 :
    ltS26_boxOk 10 ⟨2833, 2834, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_33 :
    ltS26_boxOk 10 ⟨2834, 2835, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_34 :
    ltS26_boxOk 10 ⟨2835, 2836, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_35 :
    ltS26_boxOk 10 ⟨2836, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_36 :
    ltS26_boxOk 10 ⟨2837, 2838, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_37 :
    ltS26_boxOk 10 ⟨2838, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_38 :
    ltS26_boxOk 10 ⟨2839, 2840, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_39 :
    ltS26_boxOk 10 ⟨2840, 2841, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_40 :
    ltS26_boxOk 10 ⟨2841, 2842, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_41 :
    ltS26_boxOk 10 ⟨2842, 2843, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_42 :
    ltS26_boxOk 10 ⟨2843, 2844, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_43 :
    ltS26_boxOk 10 ⟨2844, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_44 :
    ltS26_boxOk 10 ⟨2845, 2846, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_45 :
    ltS26_boxOk 10 ⟨2846, 2847, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_46 :
    ltS26_boxOk 10 ⟨2847, 2848, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_47 :
    ltS26_boxOk 10 ⟨2848, 2849, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_48 :
    ltS26_boxOk 10 ⟨2849, 2851, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_49 :
    ltS26_boxOk 10 ⟨2851, 2853, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_50 :
    ltS26_boxOk 10 ⟨2853, 2855, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_51 :
    ltS26_boxOk 10 ⟨2855, 2857, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_52 :
    ltS26_boxOk 10 ⟨2857, 2859, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_53 :
    ltS26_boxOk 10 ⟨2859, 2861, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_54 :
    ltS26_boxOk 10 ⟨2861, 2863, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_55 :
    ltS26_boxOk 10 ⟨2863, 2865, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_56 :
    ltS26_boxOk 10 ⟨2865, 2867, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_57 :
    ltS26_boxOk 10 ⟨2867, 2869, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_58 :
    ltS26_boxOk 10 ⟨2869, 2871, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_59 :
    ltS26_boxOk 10 ⟨2871, 2873, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_60 :
    ltS26_boxOk 10 ⟨2873, 2875, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_61 :
    ltS26_boxOk 10 ⟨2875, 2877, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_62 :
    ltS26_boxOk 10 ⟨2877, 2879, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_63 :
    ltS26_boxOk 10 ⟨2879, 2881, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_64 :
    ltS26_boxOk 10 ⟨2881, 2883, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_65 :
    ltS26_boxOk 10 ⟨2883, 2885, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_66 :
    ltS26_boxOk 10 ⟨2885, 2887, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_67 :
    ltS26_boxOk 10 ⟨2887, 2889, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_68 :
    ltS26_boxOk 10 ⟨2889, 2891, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_69 :
    ltS26_boxOk 10 ⟨2891, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_70 :
    ltS26_boxOk 10 ⟨2893, 2895, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_71 :
    ltS26_boxOk 10 ⟨2895, 2897, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_72 :
    ltS26_boxOk 10 ⟨2897, 2899, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_73 :
    ltS26_boxOk 10 ⟨2899, 2901, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_74 :
    ltS26_boxOk 10 ⟨2901, 2903, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_75 :
    ltS26_boxOk 10 ⟨2903, 2905, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_76 :
    ltS26_boxOk 10 ⟨2905, 2907, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_77 :
    ltS26_boxOk 10 ⟨2907, 2909, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_78 :
    ltS26_boxOk 10 ⟨2909, 2911, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_79 :
    ltS26_boxOk 10 ⟨2911, 2913, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_80 :
    ltS26_boxOk 10 ⟨2913, 2917, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_81 :
    ltS26_boxOk 10 ⟨2917, 2921, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_82 :
    ltS26_boxOk 10 ⟨2921, 2925, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_83 :
    ltS26_boxOk 10 ⟨2925, 2929, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_84 :
    ltS26_boxOk 10 ⟨2929, 2933, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_85 :
    ltS26_boxOk 10 ⟨2933, 2937, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_86 :
    ltS26_boxOk 10 ⟨2937, 2941, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_87 :
    ltS26_boxOk 10 ⟨2941, 2945, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_88 :
    ltS26_boxOk 10 ⟨2945, 2949, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_89 :
    ltS26_boxOk 10 ⟨2949, 2953, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_90 :
    ltS26_boxOk 10 ⟨2953, 2957, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_91 :
    ltS26_boxOk 10 ⟨2957, 2961, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_92 :
    ltS26_boxOk 10 ⟨2961, 2965, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_93 :
    ltS26_boxOk 10 ⟨2965, 2969, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_94 :
    ltS26_boxOk 10 ⟨2969, 2973, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_95 :
    ltS26_boxOk 10 ⟨2973, 2977, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_96 :
    ltS26_boxOk 10 ⟨2977, 2981, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_97 :
    ltS26_boxOk 10 ⟨2981, 2985, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_98 :
    ltS26_boxOk 10 ⟨2985, 2989, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_99 :
    ltS26_boxOk 10 ⟨2989, 2993, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_100 :
    ltS26_boxOk 10 ⟨2993, 2997, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_101 :
    ltS26_boxOk 10 ⟨2997, 3001, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_102 :
    ltS26_boxOk 10 ⟨3001, 3005, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_103 :
    ltS26_boxOk 10 ⟨3005, 3009, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_104 :
    ltS26_boxOk 10 ⟨3009, 3013, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_105 :
    ltS26_boxOk 10 ⟨3013, 3017, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_106 :
    ltS26_boxOk 10 ⟨3017, 3021, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_107 :
    ltS26_boxOk 10 ⟨3021, 3025, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_108 :
    ltS26_boxOk 10 ⟨3025, 3029, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_109 :
    ltS26_boxOk 10 ⟨3029, 3033, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_110 :
    ltS26_boxOk 10 ⟨3033, 3037, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_111 :
    ltS26_boxOk 10 ⟨3037, 3041, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_112 :
    ltS26_boxOk 10 ⟨3041, 3045, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_113 :
    ltS26_boxOk 10 ⟨3045, 3049, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_114 :
    ltS26_boxOk 10 ⟨3049, 3053, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_115 :
    ltS26_boxOk 10 ⟨3053, 3057, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_116 :
    ltS26_boxOk 10 ⟨3057, 3061, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_117 :
    ltS26_boxOk 10 ⟨3061, 3065, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_118 :
    ltS26_boxOk 10 ⟨3065, 3069, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_119 :
    ltS26_boxOk 10 ⟨3069, 3073, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_120 :
    ltS26_boxOk 10 ⟨3073, 3077, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_121 :
    ltS26_boxOk 10 ⟨3077, 3081, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_122 :
    ltS26_boxOk 10 ⟨3081, 3085, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_123 :
    ltS26_boxOk 10 ⟨3085, 3089, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_124 :
    ltS26_boxOk 10 ⟨3089, 3093, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_125 :
    ltS26_boxOk 10 ⟨3093, 3097, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_126 :
    ltS26_boxOk 10 ⟨3097, 3101, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_127 :
    ltS26_boxOk 10 ⟨3101, 3105, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_128 :
    ltS26_boxOk 10 ⟨3105, 3109, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_129 :
    ltS26_boxOk 10 ⟨3109, 3113, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_130 :
    ltS26_boxOk 10 ⟨3113, 3117, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_131 :
    ltS26_boxOk 10 ⟨3117, 3121, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_132 :
    ltS26_boxOk 10 ⟨3121, 3125, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_133 :
    ltS26_boxOk 10 ⟨3125, 3129, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_134 :
    ltS26_boxOk 10 ⟨3129, 3133, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_135 :
    ltS26_boxOk 10 ⟨3133, 3137, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_136 :
    ltS26_boxOk 10 ⟨3137, 3141, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_137 :
    ltS26_boxOk 10 ⟨3141, 3145, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_138 :
    ltS26_boxOk 10 ⟨3145, 3149, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_139 :
    ltS26_boxOk 10 ⟨3149, 3153, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_140 :
    ltS26_boxOk 10 ⟨3153, 3157, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_141 :
    ltS26_boxOk 10 ⟨3157, 3161, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_142 :
    ltS26_boxOk 10 ⟨3161, 3165, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_143 :
    ltS26_boxOk 10 ⟨3165, 3169, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_144 :
    ltS26_boxOk 10 ⟨3169, 3173, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_145 :
    ltS26_boxOk 10 ⟨3173, 3177, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_146 :
    ltS26_boxOk 10 ⟨3177, 3181, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_147 :
    ltS26_boxOk 10 ⟨3181, 3185, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_148 :
    ltS26_boxOk 10 ⟨3185, 3189, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_149 :
    ltS26_boxOk 10 ⟨3189, 3193, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_150 :
    ltS26_boxOk 10 ⟨3193, 3197, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_151 :
    ltS26_boxOk 10 ⟨3197, 3201, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_152 :
    ltS26_boxOk 10 ⟨3201, 3205, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_153 :
    ltS26_boxOk 10 ⟨3205, 3209, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_154 :
    ltS26_boxOk 10 ⟨3209, 3213, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_155 :
    ltS26_boxOk 10 ⟨3213, 3217, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_156 :
    ltS26_boxOk 10 ⟨3217, 3221, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_157 :
    ltS26_boxOk 10 ⟨3221, 3225, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_158 :
    ltS26_boxOk 10 ⟨3225, 3229, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_159 :
    ltS26_boxOk 10 ⟨3229, 3233, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_160 :
    ltS26_boxOk 10 ⟨3233, 3237, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_161 :
    ltS26_boxOk 10 ⟨3237, 3241, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_162 :
    ltS26_boxOk 10 ⟨3241, 3245, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_163 :
    ltS26_boxOk 10 ⟨3245, 3253, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_164 :
    ltS26_boxOk 10 ⟨3253, 3261, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_165 :
    ltS26_boxOk 10 ⟨3261, 3269, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_166 :
    ltS26_boxOk 10 ⟨3269, 3277, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_167 :
    ltS26_boxOk 10 ⟨3277, 3285, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_168 :
    ltS26_boxOk 10 ⟨3285, 3293, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_169 :
    ltS26_boxOk 10 ⟨3293, 3301, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_170 :
    ltS26_boxOk 10 ⟨3301, 3309, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_171 :
    ltS26_boxOk 10 ⟨3309, 3317, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_172 :
    ltS26_boxOk 10 ⟨3317, 3325, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_173 :
    ltS26_boxOk 10 ⟨3325, 3333, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_174 :
    ltS26_boxOk 10 ⟨3333, 3341, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_175 :
    ltS26_boxOk 10 ⟨3341, 3349, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_176 :
    ltS26_boxOk 10 ⟨3349, 3357, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_177 :
    ltS26_boxOk 10 ⟨3357, 3365, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_178 :
    ltS26_boxOk 10 ⟨3365, 3373, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_179 :
    ltS26_boxOk 10 ⟨3373, 3381, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_180 :
    ltS26_boxOk 10 ⟨3381, 3389, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_181 :
    ltS26_boxOk 10 ⟨3389, 3397, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_182 :
    ltS26_boxOk 10 ⟨3397, 3405, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_183 :
    ltS26_boxOk 10 ⟨3405, 3413, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_184 :
    ltS26_boxOk 10 ⟨3413, 3421, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_185 :
    ltS26_boxOk 10 ⟨3421, 3429, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_186 :
    ltS26_boxOk 10 ⟨3429, 3437, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_187 :
    ltS26_boxOk 10 ⟨3437, 3445, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_188 :
    ltS26_boxOk 10 ⟨3445, 3453, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_189 :
    ltS26_boxOk 10 ⟨3453, 3461, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_190 :
    ltS26_boxOk 10 ⟨3461, 3469, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_191 :
    ltS26_boxOk 10 ⟨3469, 3477, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_192 :
    ltS26_boxOk 10 ⟨3477, 3485, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_193 :
    ltS26_boxOk 10 ⟨3485, 3493, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_194 :
    ltS26_boxOk 10 ⟨3493, 3501, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_195 :
    ltS26_boxOk 10 ⟨3501, 3509, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_196 :
    ltS26_boxOk 10 ⟨3509, 3517, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_197 :
    ltS26_boxOk 10 ⟨3517, 3525, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_198 :
    ltS26_boxOk 10 ⟨3525, 3533, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_199 :
    ltS26_boxOk 10 ⟨3533, 3541, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_200 :
    ltS26_boxOk 10 ⟨3541, 3549, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_201 :
    ltS26_boxOk 10 ⟨3549, 3557, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_202 :
    ltS26_boxOk 10 ⟨3557, 3573, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_203 :
    ltS26_boxOk 10 ⟨3573, 3589, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_204 :
    ltS26_boxOk 10 ⟨3589, 3605, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_205 :
    ltS26_boxOk 10 ⟨3605, 3621, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_206 :
    ltS26_boxOk 10 ⟨3621, 3637, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_207 :
    ltS26_boxOk 10 ⟨3637, 3653, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_208 :
    ltS26_boxOk 10 ⟨3653, 3669, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_209 :
    ltS26_boxOk 10 ⟨3669, 3685, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_210 :
    ltS26_boxOk 10 ⟨3685, 3701, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_211 :
    ltS26_boxOk 10 ⟨3701, 3717, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_212 :
    ltS26_boxOk 10 ⟨3717, 3733, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_213 :
    ltS26_boxOk 10 ⟨3733, 3749, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_214 :
    ltS26_boxOk 10 ⟨3749, 3765, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_215 :
    ltS26_boxOk 10 ⟨3765, 3781, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_216 :
    ltS26_boxOk 10 ⟨3781, 3797, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_217 :
    ltS26_boxOk 10 ⟨3797, 3813, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_218 :
    ltS26_boxOk 10 ⟨3813, 3829, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_219 :
    ltS26_boxOk 10 ⟨3829, 3845, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_220 :
    ltS26_boxOk 10 ⟨3845, 3861, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_221 :
    ltS26_boxOk 10 ⟨3861, 3877, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_222 :
    ltS26_boxOk 10 ⟨3877, 3893, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_223 :
    ltS26_boxOk 10 ⟨3893, 3909, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_224 :
    ltS26_boxOk 10 ⟨3909, 3925, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_225 :
    ltS26_boxOk 10 ⟨3925, 3941, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_226 :
    ltS26_boxOk 10 ⟨3941, 3957, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_227 :
    ltS26_boxOk 10 ⟨3957, 3973, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_228 :
    ltS26_boxOk 10 ⟨3973, 3989, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_229 :
    ltS26_boxOk 10 ⟨3989, 4005, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_230 :
    ltS26_boxOk 10 ⟨4005, 4021, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_231 :
    ltS26_boxOk 10 ⟨4021, 4037, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_232 :
    ltS26_boxOk 10 ⟨4037, 4053, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_233 :
    ltS26_boxOk 10 ⟨4053, 4069, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_234 :
    ltS26_boxOk 10 ⟨4069, 4101, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_235 :
    ltS26_boxOk 10 ⟨4101, 4133, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_236 :
    ltS26_boxOk 10 ⟨4133, 4165, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_237 :
    ltS26_boxOk 10 ⟨4165, 4197, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_238 :
    ltS26_boxOk 10 ⟨4197, 4229, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_239 :
    ltS26_boxOk 10 ⟨4229, 4261, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_240 :
    ltS26_boxOk 10 ⟨4261, 4293, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_241 :
    ltS26_boxOk 10 ⟨4293, 4325, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_242 :
    ltS26_boxOk 10 ⟨4325, 4357, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_243 :
    ltS26_boxOk 10 ⟨4357, 4389, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_244 :
    ltS26_boxOk 10 ⟨4389, 4421, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_245 :
    ltS26_boxOk 10 ⟨4421, 4453, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_246 :
    ltS26_boxOk 10 ⟨4453, 4485, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_247 :
    ltS26_boxOk 10 ⟨4485, 4517, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_248 :
    ltS26_boxOk 10 ⟨4517, 4549, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_249 :
    ltS26_boxOk 10 ⟨4549, 4581, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_250 :
    ltS26_boxOk 10 ⟨4581, 4613, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_251 :
    ltS26_boxOk 10 ⟨4613, 4645, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_252 :
    ltS26_boxOk 10 ⟨4645, 4677, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_253 :
    ltS26_boxOk 10 ⟨4677, 4709, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_254 :
    ltS26_boxOk 10 ⟨4709, 4741, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_255 :
    ltS26_boxOk 10 ⟨4741, 4773, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_256 :
    ltS26_boxOk 10 ⟨4773, 4805, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_257 :
    ltS26_boxOk 10 ⟨4805, 4837, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_258 :
    ltS26_boxOk 10 ⟨4837, 4869, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_259 :
    ltS26_boxOk 10 ⟨4869, 4901, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_260 :
    ltS26_boxOk 10 ⟨4901, 4933, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_261 :
    ltS26_boxOk 10 ⟨4933, 4965, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_262 :
    ltS26_boxOk 10 ⟨4965, 5029, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_263 :
    ltS26_boxOk 10 ⟨5029, 5093, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_264 :
    ltS26_boxOk 10 ⟨5093, 5157, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_265 :
    ltS26_boxOk 10 ⟨5157, 5221, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_266 :
    ltS26_boxOk 10 ⟨5221, 5285, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_267 :
    ltS26_boxOk 10 ⟨5285, 5349, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_268 :
    ltS26_boxOk 10 ⟨5349, 5413, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_269 :
    ltS26_boxOk 10 ⟨5413, 5477, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_270 :
    ltS26_boxOk 10 ⟨5477, 5541, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_271 :
    ltS26_boxOk 10 ⟨5541, 5605, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_272 :
    ltS26_boxOk 10 ⟨5605, 5669, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_273 :
    ltS26_boxOk 10 ⟨5669, 5733, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_274 :
    ltS26_boxOk 10 ⟨5733, 5797, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_275 :
    ltS26_boxOk 10 ⟨5797, 5861, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_276 :
    ltS26_boxOk 10 ⟨5861, 5925, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_277 :
    ltS26_boxOk 10 ⟨5925, 5989, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_278 :
    ltS26_boxOk 10 ⟨5989, 6053, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_279 :
    ltS26_boxOk 10 ⟨6053, 6117, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_280 :
    ltS26_boxOk 10 ⟨6117, 6181, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_281 :
    ltS26_boxOk 10 ⟨6181, 6245, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_282 :
    ltS26_boxOk 10 ⟨6245, 6309, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_283 :
    ltS26_boxOk 10 ⟨6309, 6373, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_284 :
    ltS26_boxOk 10 ⟨6373, 6437, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_285 :
    ltS26_boxOk 10 ⟨6437, 6501, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_286 :
    ltS26_boxOk 10 ⟨6501, 6629, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_287 :
    ltS26_boxOk 10 ⟨6629, 6757, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_288 :
    ltS26_boxOk 10 ⟨6757, 6885, 256, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_289 :
    ltS26_boxOk 10 ⟨6885, 7013, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_290 :
    ltS26_boxOk 10 ⟨7013, 7141, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_291 :
    ltS26_boxOk 10 ⟨7141, 7269, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_292 :
    ltS26_boxOk 10 ⟨7269, 7397, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_293 :
    ltS26_boxOk 10 ⟨7397, 7525, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_294 :
    ltS26_boxOk 10 ⟨7525, 7653, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_295 :
    ltS26_boxOk 10 ⟨7653, 7781, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_296 :
    ltS26_boxOk 10 ⟨7781, 7909, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_297 :
    ltS26_boxOk 10 ⟨7909, 8037, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_298 :
    ltS26_boxOk 10 ⟨8037, 8165, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_299 :
    ltS26_boxOk 10 ⟨8165, 8293, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_300 :
    ltS26_boxOk 10 ⟨8293, 8421, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_301 :
    ltS26_boxOk 10 ⟨8421, 8549, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_302 :
    ltS26_boxOk 10 ⟨8549, 8677, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_303 :
    ltS26_boxOk 10 ⟨8677, 8805, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_304 :
    ltS26_boxOk 10 ⟨8805, 8933, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_305 :
    ltS26_boxOk 10 ⟨8933, 9061, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_306 :
    ltS26_boxOk 10 ⟨9061, 9189, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_307 :
    ltS26_boxOk 10 ⟨9189, 9445, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_308 :
    ltS26_boxOk 10 ⟨9445, 9701, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_309 :
    ltS26_boxOk 10 ⟨9701, 9957, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_310 :
    ltS26_boxOk 10 ⟨9957, 10213, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_311 :
    ltS26_boxOk 10 ⟨10213, 10469, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_312 :
    ltS26_boxOk 10 ⟨10469, 10725, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_313 :
    ltS26_boxOk 10 ⟨10725, 10981, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_314 :
    ltS26_boxOk 10 ⟨10981, 11237, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_315 :
    ltS26_boxOk 10 ⟨11237, 11493, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_316 :
    ltS26_boxOk 10 ⟨11493, 11749, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_317 :
    ltS26_boxOk 10 ⟨11749, 12005, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_318 :
    ltS26_boxOk 10 ⟨12005, 12261, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_319 :
    ltS26_boxOk 10 ⟨12261, 12517, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_320 :
    ltS26_boxOk 10 ⟨12517, 12773, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_321 :
    ltS26_boxOk 10 ⟨12773, 13029, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_322 :
    ltS26_boxOk 10 ⟨13029, 13285, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_323 :
    ltS26_boxOk 10 ⟨13285, 13541, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_324 :
    ltS26_boxOk 10 ⟨13541, 13797, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_325 :
    ltS26_boxOk 10 ⟨13797, 14053, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_326 :
    ltS26_boxOk 10 ⟨14053, 14309, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_327 :
    ltS26_boxOk 10 ⟨14309, 14821, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_328 :
    ltS26_boxOk 10 ⟨14821, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      2873 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      11 1 (ltS26_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_59 <|
  hr
private theorem ltS26_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      3073 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      2873 256 (ltS26_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_119 <|
  hr
private theorem ltS26_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      3381 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      3073 256 (ltS26_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_179 <|
  hr
private theorem ltS26_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      4261 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      3381 256 (ltS26_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_239 <|
  hr
private theorem ltS26_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      8293 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      4261 256 (ltS26_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_299 <|
  hr
private theorem ltS26_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      8293 256 ltS26_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp10_328 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS26_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      10 60 1
      11 1 ltS26_sp10_boxes = true :=
  ltS26_sp10_ok_s0 <|
  ltS26_sp10_ok_s1 <|
  ltS26_sp10_ok_s2 <|
  ltS26_sp10_ok_s3 <|
  ltS26_sp10_ok_s4 <|
  ltS26_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
