/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS43Core

/-!
# Single Spin Chunk 4 for `[0.51125, 0.51185] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS43` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS43_sp10_0 :
    ltS43_boxOk 10 ⟨2816, 2817, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_1 :
    ltS43_boxOk 10 ⟨2817, 2819, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_2 :
    ltS43_boxOk 10 ⟨2819, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_3 :
    ltS43_boxOk 10 ⟨2821, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_4 :
    ltS43_boxOk 10 ⟨2823, 2825, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_5 :
    ltS43_boxOk 10 ⟨2825, 2827, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_6 :
    ltS43_boxOk 10 ⟨2827, 2831, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_7 :
    ltS43_boxOk 10 ⟨2831, 2835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_8 :
    ltS43_boxOk 10 ⟨2835, 2839, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_9 :
    ltS43_boxOk 10 ⟨2839, 2843, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_10 :
    ltS43_boxOk 10 ⟨2843, 2847, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_11 :
    ltS43_boxOk 10 ⟨2847, 2851, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_12 :
    ltS43_boxOk 10 ⟨2851, 2855, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_13 :
    ltS43_boxOk 10 ⟨2855, 2859, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_14 :
    ltS43_boxOk 10 ⟨2859, 2863, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_15 :
    ltS43_boxOk 10 ⟨2863, 2867, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_16 :
    ltS43_boxOk 10 ⟨2867, 2871, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_17 :
    ltS43_boxOk 10 ⟨2871, 2875, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_18 :
    ltS43_boxOk 10 ⟨2875, 2879, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_19 :
    ltS43_boxOk 10 ⟨2879, 2883, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_20 :
    ltS43_boxOk 10 ⟨2883, 2887, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_21 :
    ltS43_boxOk 10 ⟨2887, 2891, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_22 :
    ltS43_boxOk 10 ⟨2891, 2895, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_23 :
    ltS43_boxOk 10 ⟨2895, 2899, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_24 :
    ltS43_boxOk 10 ⟨2899, 2903, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_25 :
    ltS43_boxOk 10 ⟨2903, 2907, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_26 :
    ltS43_boxOk 10 ⟨2907, 2911, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_27 :
    ltS43_boxOk 10 ⟨2911, 2915, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_28 :
    ltS43_boxOk 10 ⟨2915, 2919, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_29 :
    ltS43_boxOk 10 ⟨2919, 2923, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_30 :
    ltS43_boxOk 10 ⟨2923, 2927, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_31 :
    ltS43_boxOk 10 ⟨2927, 2931, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_32 :
    ltS43_boxOk 10 ⟨2931, 2935, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_33 :
    ltS43_boxOk 10 ⟨2935, 2939, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_34 :
    ltS43_boxOk 10 ⟨2939, 2943, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_35 :
    ltS43_boxOk 10 ⟨2943, 2947, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_36 :
    ltS43_boxOk 10 ⟨2947, 2951, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_37 :
    ltS43_boxOk 10 ⟨2951, 2955, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_38 :
    ltS43_boxOk 10 ⟨2955, 2959, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_39 :
    ltS43_boxOk 10 ⟨2959, 2963, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_40 :
    ltS43_boxOk 10 ⟨2963, 2967, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_41 :
    ltS43_boxOk 10 ⟨2967, 2971, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_42 :
    ltS43_boxOk 10 ⟨2971, 2975, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_43 :
    ltS43_boxOk 10 ⟨2975, 2979, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_44 :
    ltS43_boxOk 10 ⟨2979, 2983, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_45 :
    ltS43_boxOk 10 ⟨2983, 2987, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_46 :
    ltS43_boxOk 10 ⟨2987, 2991, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_47 :
    ltS43_boxOk 10 ⟨2991, 2995, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_48 :
    ltS43_boxOk 10 ⟨2995, 2999, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_49 :
    ltS43_boxOk 10 ⟨2999, 3003, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_50 :
    ltS43_boxOk 10 ⟨3003, 3007, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_51 :
    ltS43_boxOk 10 ⟨3007, 3011, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_52 :
    ltS43_boxOk 10 ⟨3011, 3015, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_53 :
    ltS43_boxOk 10 ⟨3015, 3019, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_54 :
    ltS43_boxOk 10 ⟨3019, 3023, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_55 :
    ltS43_boxOk 10 ⟨3023, 3027, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_56 :
    ltS43_boxOk 10 ⟨3027, 3031, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_57 :
    ltS43_boxOk 10 ⟨3031, 3035, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_58 :
    ltS43_boxOk 10 ⟨3035, 3039, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_59 :
    ltS43_boxOk 10 ⟨3039, 3043, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_60 :
    ltS43_boxOk 10 ⟨3043, 3047, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_61 :
    ltS43_boxOk 10 ⟨3047, 3051, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_62 :
    ltS43_boxOk 10 ⟨3051, 3055, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_63 :
    ltS43_boxOk 10 ⟨3055, 3059, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_64 :
    ltS43_boxOk 10 ⟨3059, 3063, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_65 :
    ltS43_boxOk 10 ⟨3063, 3067, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_66 :
    ltS43_boxOk 10 ⟨3067, 3071, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_67 :
    ltS43_boxOk 10 ⟨3071, 3075, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_68 :
    ltS43_boxOk 10 ⟨3075, 3079, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_69 :
    ltS43_boxOk 10 ⟨3079, 3083, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_70 :
    ltS43_boxOk 10 ⟨3083, 3087, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_71 :
    ltS43_boxOk 10 ⟨3087, 3091, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_72 :
    ltS43_boxOk 10 ⟨3091, 3095, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_73 :
    ltS43_boxOk 10 ⟨3095, 3099, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_74 :
    ltS43_boxOk 10 ⟨3099, 3103, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_75 :
    ltS43_boxOk 10 ⟨3103, 3107, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_76 :
    ltS43_boxOk 10 ⟨3107, 3111, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_77 :
    ltS43_boxOk 10 ⟨3111, 3115, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_78 :
    ltS43_boxOk 10 ⟨3115, 3119, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_79 :
    ltS43_boxOk 10 ⟨3119, 3127, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_80 :
    ltS43_boxOk 10 ⟨3127, 3135, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_81 :
    ltS43_boxOk 10 ⟨3135, 3143, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_82 :
    ltS43_boxOk 10 ⟨3143, 3151, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_83 :
    ltS43_boxOk 10 ⟨3151, 3159, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_84 :
    ltS43_boxOk 10 ⟨3159, 3167, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_85 :
    ltS43_boxOk 10 ⟨3167, 3175, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_86 :
    ltS43_boxOk 10 ⟨3175, 3183, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_87 :
    ltS43_boxOk 10 ⟨3183, 3191, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_88 :
    ltS43_boxOk 10 ⟨3191, 3199, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_89 :
    ltS43_boxOk 10 ⟨3199, 3207, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_90 :
    ltS43_boxOk 10 ⟨3207, 3215, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_91 :
    ltS43_boxOk 10 ⟨3215, 3223, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_92 :
    ltS43_boxOk 10 ⟨3223, 3231, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_93 :
    ltS43_boxOk 10 ⟨3231, 3239, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_94 :
    ltS43_boxOk 10 ⟨3239, 3247, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_95 :
    ltS43_boxOk 10 ⟨3247, 3255, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_96 :
    ltS43_boxOk 10 ⟨3255, 3263, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_97 :
    ltS43_boxOk 10 ⟨3263, 3279, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_98 :
    ltS43_boxOk 10 ⟨3279, 3295, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_99 :
    ltS43_boxOk 10 ⟨3295, 3311, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_100 :
    ltS43_boxOk 10 ⟨3311, 3327, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_101 :
    ltS43_boxOk 10 ⟨3327, 3343, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_102 :
    ltS43_boxOk 10 ⟨3343, 3359, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_103 :
    ltS43_boxOk 10 ⟨3359, 3375, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_104 :
    ltS43_boxOk 10 ⟨3375, 3391, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_105 :
    ltS43_boxOk 10 ⟨3391, 3407, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_106 :
    ltS43_boxOk 10 ⟨3407, 3423, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_107 :
    ltS43_boxOk 10 ⟨3423, 3439, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_108 :
    ltS43_boxOk 10 ⟨3439, 3455, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_109 :
    ltS43_boxOk 10 ⟨3455, 3471, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_110 :
    ltS43_boxOk 10 ⟨3471, 3487, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_111 :
    ltS43_boxOk 10 ⟨3487, 3503, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_112 :
    ltS43_boxOk 10 ⟨3503, 3519, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_113 :
    ltS43_boxOk 10 ⟨3519, 3551, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_114 :
    ltS43_boxOk 10 ⟨3551, 3583, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_115 :
    ltS43_boxOk 10 ⟨3583, 3615, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_116 :
    ltS43_boxOk 10 ⟨3615, 3647, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_117 :
    ltS43_boxOk 10 ⟨3647, 3679, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_118 :
    ltS43_boxOk 10 ⟨3679, 3711, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_119 :
    ltS43_boxOk 10 ⟨3711, 3743, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_120 :
    ltS43_boxOk 10 ⟨3743, 3775, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_121 :
    ltS43_boxOk 10 ⟨3775, 3807, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_122 :
    ltS43_boxOk 10 ⟨3807, 3839, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_123 :
    ltS43_boxOk 10 ⟨3839, 3871, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_124 :
    ltS43_boxOk 10 ⟨3871, 3903, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_125 :
    ltS43_boxOk 10 ⟨3903, 3935, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_126 :
    ltS43_boxOk 10 ⟨3935, 3967, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_127 :
    ltS43_boxOk 10 ⟨3967, 3999, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_128 :
    ltS43_boxOk 10 ⟨3999, 4063, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_129 :
    ltS43_boxOk 10 ⟨4063, 4127, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_130 :
    ltS43_boxOk 10 ⟨4127, 4191, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_131 :
    ltS43_boxOk 10 ⟨4191, 4255, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_132 :
    ltS43_boxOk 10 ⟨4255, 4319, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_133 :
    ltS43_boxOk 10 ⟨4319, 4383, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_134 :
    ltS43_boxOk 10 ⟨4383, 4447, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_135 :
    ltS43_boxOk 10 ⟨4447, 4511, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_136 :
    ltS43_boxOk 10 ⟨4511, 4575, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_137 :
    ltS43_boxOk 10 ⟨4575, 4639, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_138 :
    ltS43_boxOk 10 ⟨4639, 4703, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_139 :
    ltS43_boxOk 10 ⟨4703, 4767, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_140 :
    ltS43_boxOk 10 ⟨4767, 4831, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_141 :
    ltS43_boxOk 10 ⟨4831, 4959, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_142 :
    ltS43_boxOk 10 ⟨4959, 5087, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_143 :
    ltS43_boxOk 10 ⟨5087, 5215, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_144 :
    ltS43_boxOk 10 ⟨5215, 5343, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_145 :
    ltS43_boxOk 10 ⟨5343, 5471, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_146 :
    ltS43_boxOk 10 ⟨5471, 5599, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_147 :
    ltS43_boxOk 10 ⟨5599, 5727, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_148 :
    ltS43_boxOk 10 ⟨5727, 5855, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_149 :
    ltS43_boxOk 10 ⟨5855, 5983, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_150 :
    ltS43_boxOk 10 ⟨5983, 6111, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_151 :
    ltS43_boxOk 10 ⟨6111, 6239, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_152 :
    ltS43_boxOk 10 ⟨6239, 6367, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_153 :
    ltS43_boxOk 10 ⟨6367, 6623, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_154 :
    ltS43_boxOk 10 ⟨6623, 6879, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_155 :
    ltS43_boxOk 10 ⟨6879, 7135, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_156 :
    ltS43_boxOk 10 ⟨7135, 7391, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_157 :
    ltS43_boxOk 10 ⟨7391, 7647, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_158 :
    ltS43_boxOk 10 ⟨7647, 7903, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_159 :
    ltS43_boxOk 10 ⟨7903, 8159, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_160 :
    ltS43_boxOk 10 ⟨8159, 8415, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_161 :
    ltS43_boxOk 10 ⟨8415, 8671, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_162 :
    ltS43_boxOk 10 ⟨8671, 8927, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_163 :
    ltS43_boxOk 10 ⟨8927, 9183, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_164 :
    ltS43_boxOk 10 ⟨9183, 9695, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_165 :
    ltS43_boxOk 10 ⟨9695, 10207, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_166 :
    ltS43_boxOk 10 ⟨10207, 10719, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_167 :
    ltS43_boxOk 10 ⟨10719, 11231, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_168 :
    ltS43_boxOk 10 ⟨11231, 11743, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_169 :
    ltS43_boxOk 10 ⟨11743, 12255, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_170 :
    ltS43_boxOk 10 ⟨12255, 12767, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_171 :
    ltS43_boxOk 10 ⟨12767, 13279, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_172 :
    ltS43_boxOk 10 ⟨13279, 13791, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_173 :
    ltS43_boxOk 10 ⟨13791, 14303, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_174 :
    ltS43_boxOk 10 ⟨14303, 14815, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_175 :
    ltS43_boxOk 10 ⟨14815, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      10 60 1
      3043 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      10 60 1
      11 1 (ltS43_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_59 <|
  hr
private theorem ltS43_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      10 60 1
      3743 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      10 60 1
      3043 256 (ltS43_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_119 <|
  hr
private theorem ltS43_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      10 60 1
      3743 256 ltS43_sp10_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp10_175 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS43_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      10 60 1
      11 1 ltS43_sp10_boxes = true :=
  ltS43_sp10_ok_s0 <|
  ltS43_sp10_ok_s1 <|
  ltS43_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
