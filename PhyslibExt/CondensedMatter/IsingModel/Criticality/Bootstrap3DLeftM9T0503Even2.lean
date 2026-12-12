/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0503Core

/-!
# Mixed Even Chunk 2 for `[0.515,0.516]x[1.3935,1.394]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t05_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_03_ev4_0 :
    m9t05_03_evBoxOk 4 ⟨2560, 2561, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_1 :
    m9t05_03_evBoxOk 4 ⟨2561, 2563, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_2 :
    m9t05_03_evBoxOk 4 ⟨2563, 2567, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_3 :
    m9t05_03_evBoxOk 4 ⟨2567, 2571, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_4 :
    m9t05_03_evBoxOk 4 ⟨2571, 2575, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_5 :
    m9t05_03_evBoxOk 4 ⟨2575, 2579, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_6 :
    m9t05_03_evBoxOk 4 ⟨2579, 2583, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_7 :
    m9t05_03_evBoxOk 4 ⟨2583, 2587, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_8 :
    m9t05_03_evBoxOk 4 ⟨2587, 2591, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_9 :
    m9t05_03_evBoxOk 4 ⟨2591, 2595, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_10 :
    m9t05_03_evBoxOk 4 ⟨2595, 2599, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_11 :
    m9t05_03_evBoxOk 4 ⟨2599, 2603, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_12 :
    m9t05_03_evBoxOk 4 ⟨2603, 2607, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_13 :
    m9t05_03_evBoxOk 4 ⟨2607, 2611, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_14 :
    m9t05_03_evBoxOk 4 ⟨2611, 2615, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_15 :
    m9t05_03_evBoxOk 4 ⟨2615, 2619, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_16 :
    m9t05_03_evBoxOk 4 ⟨2619, 2623, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_17 :
    m9t05_03_evBoxOk 4 ⟨2623, 2627, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_18 :
    m9t05_03_evBoxOk 4 ⟨2627, 2631, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_19 :
    m9t05_03_evBoxOk 4 ⟨2631, 2635, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_20 :
    m9t05_03_evBoxOk 4 ⟨2635, 2639, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_21 :
    m9t05_03_evBoxOk 4 ⟨2639, 2643, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_22 :
    m9t05_03_evBoxOk 4 ⟨2643, 2647, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_23 :
    m9t05_03_evBoxOk 4 ⟨2647, 2651, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_24 :
    m9t05_03_evBoxOk 4 ⟨2651, 2655, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_25 :
    m9t05_03_evBoxOk 4 ⟨2655, 2659, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_26 :
    m9t05_03_evBoxOk 4 ⟨2659, 2663, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_27 :
    m9t05_03_evBoxOk 4 ⟨2663, 2667, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_28 :
    m9t05_03_evBoxOk 4 ⟨2667, 2671, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_29 :
    m9t05_03_evBoxOk 4 ⟨2671, 2675, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_30 :
    m9t05_03_evBoxOk 4 ⟨2675, 2679, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_31 :
    m9t05_03_evBoxOk 4 ⟨2679, 2687, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_32 :
    m9t05_03_evBoxOk 4 ⟨2687, 2695, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_33 :
    m9t05_03_evBoxOk 4 ⟨2695, 2703, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_34 :
    m9t05_03_evBoxOk 4 ⟨2703, 2711, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_35 :
    m9t05_03_evBoxOk 4 ⟨2711, 2719, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_36 :
    m9t05_03_evBoxOk 4 ⟨2719, 2727, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_37 :
    m9t05_03_evBoxOk 4 ⟨2727, 2735, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_38 :
    m9t05_03_evBoxOk 4 ⟨2735, 2743, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_39 :
    m9t05_03_evBoxOk 4 ⟨2743, 2751, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_40 :
    m9t05_03_evBoxOk 4 ⟨2751, 2759, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_41 :
    m9t05_03_evBoxOk 4 ⟨2759, 2767, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_42 :
    m9t05_03_evBoxOk 4 ⟨2767, 2775, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_43 :
    m9t05_03_evBoxOk 4 ⟨2775, 2779, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_44 :
    m9t05_03_evBoxOk 4 ⟨2779, 2783, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_45 :
    m9t05_03_evBoxOk 4 ⟨2783, 2787, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_46 :
    m9t05_03_evBoxOk 4 ⟨2787, 2791, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_47 :
    m9t05_03_evBoxOk 4 ⟨2791, 2795, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_48 :
    m9t05_03_evBoxOk 4 ⟨2795, 2799, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_49 :
    m9t05_03_evBoxOk 4 ⟨2799, 2803, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_50 :
    m9t05_03_evBoxOk 4 ⟨2803, 2807, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_51 :
    m9t05_03_evBoxOk 4 ⟨2807, 2811, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_52 :
    m9t05_03_evBoxOk 4 ⟨2811, 2815, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_53 :
    m9t05_03_evBoxOk 4 ⟨2815, 2819, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_54 :
    m9t05_03_evBoxOk 4 ⟨2819, 2823, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_55 :
    m9t05_03_evBoxOk 4 ⟨2823, 2827, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_56 :
    m9t05_03_evBoxOk 4 ⟨2827, 2831, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_57 :
    m9t05_03_evBoxOk 4 ⟨2831, 2835, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_58 :
    m9t05_03_evBoxOk 4 ⟨2835, 2839, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_59 :
    m9t05_03_evBoxOk 4 ⟨2839, 2843, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_60 :
    m9t05_03_evBoxOk 4 ⟨2843, 2847, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_61 :
    m9t05_03_evBoxOk 4 ⟨2847, 2851, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_62 :
    m9t05_03_evBoxOk 4 ⟨2851, 2855, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_63 :
    m9t05_03_evBoxOk 4 ⟨2855, 2859, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_64 :
    m9t05_03_evBoxOk 4 ⟨2859, 2863, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_65 :
    m9t05_03_evBoxOk 4 ⟨2863, 2867, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_66 :
    m9t05_03_evBoxOk 4 ⟨2867, 2871, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_67 :
    m9t05_03_evBoxOk 4 ⟨2871, 2875, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_68 :
    m9t05_03_evBoxOk 4 ⟨2875, 2879, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_69 :
    m9t05_03_evBoxOk 4 ⟨2879, 2883, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_70 :
    m9t05_03_evBoxOk 4 ⟨2883, 2887, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_71 :
    m9t05_03_evBoxOk 4 ⟨2887, 2891, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_72 :
    m9t05_03_evBoxOk 4 ⟨2891, 2895, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_73 :
    m9t05_03_evBoxOk 4 ⟨2895, 2899, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_74 :
    m9t05_03_evBoxOk 4 ⟨2899, 2903, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_75 :
    m9t05_03_evBoxOk 4 ⟨2903, 2907, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_76 :
    m9t05_03_evBoxOk 4 ⟨2907, 2911, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_77 :
    m9t05_03_evBoxOk 4 ⟨2911, 2915, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_78 :
    m9t05_03_evBoxOk 4 ⟨2915, 2919, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_79 :
    m9t05_03_evBoxOk 4 ⟨2919, 2923, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_80 :
    m9t05_03_evBoxOk 4 ⟨2923, 2927, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_81 :
    m9t05_03_evBoxOk 4 ⟨2927, 2931, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_82 :
    m9t05_03_evBoxOk 4 ⟨2931, 2935, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_83 :
    m9t05_03_evBoxOk 4 ⟨2935, 2943, 512, 22, 8, 2⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_84 :
    m9t05_03_evBoxOk 4 ⟨2943, 2951, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_85 :
    m9t05_03_evBoxOk 4 ⟨2951, 2959, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_86 :
    m9t05_03_evBoxOk 4 ⟨2959, 2967, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_87 :
    m9t05_03_evBoxOk 4 ⟨2967, 2975, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_88 :
    m9t05_03_evBoxOk 4 ⟨2975, 2983, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_89 :
    m9t05_03_evBoxOk 4 ⟨2983, 2991, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_90 :
    m9t05_03_evBoxOk 4 ⟨2991, 2999, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_91 :
    m9t05_03_evBoxOk 4 ⟨2999, 3007, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_92 :
    m9t05_03_evBoxOk 4 ⟨3007, 3015, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_93 :
    m9t05_03_evBoxOk 4 ⟨3015, 3023, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_94 :
    m9t05_03_evBoxOk 4 ⟨3023, 3031, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_95 :
    m9t05_03_evBoxOk 4 ⟨3031, 3039, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_96 :
    m9t05_03_evBoxOk 4 ⟨3039, 3047, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_97 :
    m9t05_03_evBoxOk 4 ⟨3047, 3055, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_98 :
    m9t05_03_evBoxOk 4 ⟨3055, 3063, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_99 :
    m9t05_03_evBoxOk 4 ⟨3063, 3071, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_100 :
    m9t05_03_evBoxOk 4 ⟨3071, 3079, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_101 :
    m9t05_03_evBoxOk 4 ⟨3079, 3087, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_102 :
    m9t05_03_evBoxOk 4 ⟨3087, 3095, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_103 :
    m9t05_03_evBoxOk 4 ⟨3095, 3103, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_104 :
    m9t05_03_evBoxOk 4 ⟨3103, 3111, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_105 :
    m9t05_03_evBoxOk 4 ⟨3111, 3119, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_106 :
    m9t05_03_evBoxOk 4 ⟨3119, 3127, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_107 :
    m9t05_03_evBoxOk 4 ⟨3127, 3135, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_108 :
    m9t05_03_evBoxOk 4 ⟨3135, 3143, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_109 :
    m9t05_03_evBoxOk 4 ⟨3143, 3151, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_110 :
    m9t05_03_evBoxOk 4 ⟨3151, 3159, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_111 :
    m9t05_03_evBoxOk 4 ⟨3159, 3167, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_112 :
    m9t05_03_evBoxOk 4 ⟨3167, 3175, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_113 :
    m9t05_03_evBoxOk 4 ⟨3175, 3183, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_114 :
    m9t05_03_evBoxOk 4 ⟨3183, 3191, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_115 :
    m9t05_03_evBoxOk 4 ⟨3191, 3199, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_116 :
    m9t05_03_evBoxOk 4 ⟨3199, 3207, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_117 :
    m9t05_03_evBoxOk 4 ⟨3207, 3215, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_118 :
    m9t05_03_evBoxOk 4 ⟨3215, 3223, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_119 :
    m9t05_03_evBoxOk 4 ⟨3223, 3231, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_120 :
    m9t05_03_evBoxOk 4 ⟨3231, 3239, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_121 :
    m9t05_03_evBoxOk 4 ⟨3239, 3247, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_122 :
    m9t05_03_evBoxOk 4 ⟨3247, 3255, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_123 :
    m9t05_03_evBoxOk 4 ⟨3255, 3263, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_124 :
    m9t05_03_evBoxOk 4 ⟨3263, 3271, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_125 :
    m9t05_03_evBoxOk 4 ⟨3271, 3279, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_126 :
    m9t05_03_evBoxOk 4 ⟨3279, 3287, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_127 :
    m9t05_03_evBoxOk 4 ⟨3287, 3295, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_128 :
    m9t05_03_evBoxOk 4 ⟨3295, 3303, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_129 :
    m9t05_03_evBoxOk 4 ⟨3303, 3311, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_130 :
    m9t05_03_evBoxOk 4 ⟨3311, 3319, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_131 :
    m9t05_03_evBoxOk 4 ⟨3319, 3327, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_132 :
    m9t05_03_evBoxOk 4 ⟨3327, 3335, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_133 :
    m9t05_03_evBoxOk 4 ⟨3335, 3343, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_134 :
    m9t05_03_evBoxOk 4 ⟨3343, 3351, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_135 :
    m9t05_03_evBoxOk 4 ⟨3351, 3359, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_136 :
    m9t05_03_evBoxOk 4 ⟨3359, 3367, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_137 :
    m9t05_03_evBoxOk 4 ⟨3367, 3375, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_138 :
    m9t05_03_evBoxOk 4 ⟨3375, 3383, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_139 :
    m9t05_03_evBoxOk 4 ⟨3383, 3391, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_140 :
    m9t05_03_evBoxOk 4 ⟨3391, 3399, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_141 :
    m9t05_03_evBoxOk 4 ⟨3399, 3407, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_142 :
    m9t05_03_evBoxOk 4 ⟨3407, 3415, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_143 :
    m9t05_03_evBoxOk 4 ⟨3415, 3423, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_144 :
    m9t05_03_evBoxOk 4 ⟨3423, 3431, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_145 :
    m9t05_03_evBoxOk 4 ⟨3431, 3439, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_146 :
    m9t05_03_evBoxOk 4 ⟨3439, 3447, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_147 :
    m9t05_03_evBoxOk 4 ⟨3447, 3455, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_148 :
    m9t05_03_evBoxOk 4 ⟨3455, 3463, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_149 :
    m9t05_03_evBoxOk 4 ⟨3463, 3471, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_150 :
    m9t05_03_evBoxOk 4 ⟨3471, 3479, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_151 :
    m9t05_03_evBoxOk 4 ⟨3479, 3487, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_152 :
    m9t05_03_evBoxOk 4 ⟨3487, 3495, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_153 :
    m9t05_03_evBoxOk 4 ⟨3495, 3503, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_154 :
    m9t05_03_evBoxOk 4 ⟨3503, 3511, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_155 :
    m9t05_03_evBoxOk 4 ⟨3511, 3519, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_156 :
    m9t05_03_evBoxOk 4 ⟨3519, 3527, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_157 :
    m9t05_03_evBoxOk 4 ⟨3527, 3535, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_158 :
    m9t05_03_evBoxOk 4 ⟨3535, 3543, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_159 :
    m9t05_03_evBoxOk 4 ⟨3543, 3551, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_160 :
    m9t05_03_evBoxOk 4 ⟨3551, 3559, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_161 :
    m9t05_03_evBoxOk 4 ⟨3559, 3567, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_162 :
    m9t05_03_evBoxOk 4 ⟨3567, 3575, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_163 :
    m9t05_03_evBoxOk 4 ⟨3575, 3583, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_164 :
    m9t05_03_evBoxOk 4 ⟨3583, 3591, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_165 :
    m9t05_03_evBoxOk 4 ⟨3591, 3599, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_166 :
    m9t05_03_evBoxOk 4 ⟨3599, 3607, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_167 :
    m9t05_03_evBoxOk 4 ⟨3607, 3615, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_168 :
    m9t05_03_evBoxOk 4 ⟨3615, 3623, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_169 :
    m9t05_03_evBoxOk 4 ⟨3623, 3631, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_170 :
    m9t05_03_evBoxOk 4 ⟨3631, 3639, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_171 :
    m9t05_03_evBoxOk 4 ⟨3639, 3647, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_172 :
    m9t05_03_evBoxOk 4 ⟨3647, 3655, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_173 :
    m9t05_03_evBoxOk 4 ⟨3655, 3663, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_174 :
    m9t05_03_evBoxOk 4 ⟨3663, 3671, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_175 :
    m9t05_03_evBoxOk 4 ⟨3671, 3679, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_176 :
    m9t05_03_evBoxOk 4 ⟨3679, 3687, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_177 :
    m9t05_03_evBoxOk 4 ⟨3687, 3695, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_178 :
    m9t05_03_evBoxOk 4 ⟨3695, 3703, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_179 :
    m9t05_03_evBoxOk 4 ⟨3703, 3711, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_180 :
    m9t05_03_evBoxOk 4 ⟨3711, 3719, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_181 :
    m9t05_03_evBoxOk 4 ⟨3719, 3727, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_182 :
    m9t05_03_evBoxOk 4 ⟨3727, 3735, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_183 :
    m9t05_03_evBoxOk 4 ⟨3735, 3743, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_184 :
    m9t05_03_evBoxOk 4 ⟨3743, 3751, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_185 :
    m9t05_03_evBoxOk 4 ⟨3751, 3759, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_186 :
    m9t05_03_evBoxOk 4 ⟨3759, 3767, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_187 :
    m9t05_03_evBoxOk 4 ⟨3767, 3775, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_188 :
    m9t05_03_evBoxOk 4 ⟨3775, 3783, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_189 :
    m9t05_03_evBoxOk 4 ⟨3783, 3791, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_190 :
    m9t05_03_evBoxOk 4 ⟨3791, 3799, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_191 :
    m9t05_03_evBoxOk 4 ⟨3799, 3803, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_192 :
    m9t05_03_evBoxOk 4 ⟨3803, 3807, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_193 :
    m9t05_03_evBoxOk 4 ⟨3807, 3811, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_194 :
    m9t05_03_evBoxOk 4 ⟨3811, 3815, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_195 :
    m9t05_03_evBoxOk 4 ⟨3815, 3819, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_196 :
    m9t05_03_evBoxOk 4 ⟨3819, 3823, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_197 :
    m9t05_03_evBoxOk 4 ⟨3823, 3827, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_198 :
    m9t05_03_evBoxOk 4 ⟨3827, 3831, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_199 :
    m9t05_03_evBoxOk 4 ⟨3831, 3835, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_200 :
    m9t05_03_evBoxOk 4 ⟨3835, 3839, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_201 :
    m9t05_03_evBoxOk 4 ⟨3839, 3843, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_202 :
    m9t05_03_evBoxOk 4 ⟨3843, 3847, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_203 :
    m9t05_03_evBoxOk 4 ⟨3847, 3851, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_204 :
    m9t05_03_evBoxOk 4 ⟨3851, 3855, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_205 :
    m9t05_03_evBoxOk 4 ⟨3855, 3859, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_206 :
    m9t05_03_evBoxOk 4 ⟨3859, 3863, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_207 :
    m9t05_03_evBoxOk 4 ⟨3863, 3867, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_208 :
    m9t05_03_evBoxOk 4 ⟨3867, 3871, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_209 :
    m9t05_03_evBoxOk 4 ⟨3871, 3875, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_210 :
    m9t05_03_evBoxOk 4 ⟨3875, 3879, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_211 :
    m9t05_03_evBoxOk 4 ⟨3879, 3883, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_212 :
    m9t05_03_evBoxOk 4 ⟨3883, 3887, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_213 :
    m9t05_03_evBoxOk 4 ⟨3887, 3891, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_214 :
    m9t05_03_evBoxOk 4 ⟨3891, 3895, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_215 :
    m9t05_03_evBoxOk 4 ⟨3895, 3899, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_216 :
    m9t05_03_evBoxOk 4 ⟨3899, 3903, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_217 :
    m9t05_03_evBoxOk 4 ⟨3903, 3907, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_218 :
    m9t05_03_evBoxOk 4 ⟨3907, 3911, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_219 :
    m9t05_03_evBoxOk 4 ⟨3911, 3915, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_220 :
    m9t05_03_evBoxOk 4 ⟨3915, 3919, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_221 :
    m9t05_03_evBoxOk 4 ⟨3919, 3923, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_222 :
    m9t05_03_evBoxOk 4 ⟨3923, 3927, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_223 :
    m9t05_03_evBoxOk 4 ⟨3927, 3931, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_224 :
    m9t05_03_evBoxOk 4 ⟨3931, 3935, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_225 :
    m9t05_03_evBoxOk 4 ⟨3935, 3939, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_226 :
    m9t05_03_evBoxOk 4 ⟨3939, 3943, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_227 :
    m9t05_03_evBoxOk 4 ⟨3943, 3947, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_228 :
    m9t05_03_evBoxOk 4 ⟨3947, 3951, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_229 :
    m9t05_03_evBoxOk 4 ⟨3951, 3955, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_230 :
    m9t05_03_evBoxOk 4 ⟨3955, 3959, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_231 :
    m9t05_03_evBoxOk 4 ⟨3959, 3963, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_232 :
    m9t05_03_evBoxOk 4 ⟨3963, 3967, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_233 :
    m9t05_03_evBoxOk 4 ⟨3967, 3971, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_234 :
    m9t05_03_evBoxOk 4 ⟨3971, 3975, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_235 :
    m9t05_03_evBoxOk 4 ⟨3975, 3979, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_236 :
    m9t05_03_evBoxOk 4 ⟨3979, 3983, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_237 :
    m9t05_03_evBoxOk 4 ⟨3983, 3987, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_238 :
    m9t05_03_evBoxOk 4 ⟨3987, 3991, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_239 :
    m9t05_03_evBoxOk 4 ⟨3991, 3999, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_240 :
    m9t05_03_evBoxOk 4 ⟨3999, 4007, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_241 :
    m9t05_03_evBoxOk 4 ⟨4007, 4015, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_242 :
    m9t05_03_evBoxOk 4 ⟨4015, 4023, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_243 :
    m9t05_03_evBoxOk 4 ⟨4023, 4031, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_244 :
    m9t05_03_evBoxOk 4 ⟨4031, 4039, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_245 :
    m9t05_03_evBoxOk 4 ⟨4039, 4047, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_246 :
    m9t05_03_evBoxOk 4 ⟨4047, 4055, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_247 :
    m9t05_03_evBoxOk 4 ⟨4055, 4063, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_248 :
    m9t05_03_evBoxOk 4 ⟨4063, 4071, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_249 :
    m9t05_03_evBoxOk 4 ⟨4071, 4079, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_250 :
    m9t05_03_evBoxOk 4 ⟨4079, 4087, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_251 :
    m9t05_03_evBoxOk 4 ⟨4087, 4095, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_252 :
    m9t05_03_evBoxOk 4 ⟨4095, 4103, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_253 :
    m9t05_03_evBoxOk 4 ⟨4103, 4111, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_254 :
    m9t05_03_evBoxOk 4 ⟨4111, 4119, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_255 :
    m9t05_03_evBoxOk 4 ⟨4119, 4127, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_256 :
    m9t05_03_evBoxOk 4 ⟨4127, 4135, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_257 :
    m9t05_03_evBoxOk 4 ⟨4135, 4143, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_258 :
    m9t05_03_evBoxOk 4 ⟨4143, 4151, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_259 :
    m9t05_03_evBoxOk 4 ⟨4151, 4159, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_260 :
    m9t05_03_evBoxOk 4 ⟨4159, 4167, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_261 :
    m9t05_03_evBoxOk 4 ⟨4167, 4175, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_262 :
    m9t05_03_evBoxOk 4 ⟨4175, 4183, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_263 :
    m9t05_03_evBoxOk 4 ⟨4183, 4191, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_264 :
    m9t05_03_evBoxOk 4 ⟨4191, 4199, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_265 :
    m9t05_03_evBoxOk 4 ⟨4199, 4207, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_266 :
    m9t05_03_evBoxOk 4 ⟨4207, 4215, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_267 :
    m9t05_03_evBoxOk 4 ⟨4215, 4231, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_268 :
    m9t05_03_evBoxOk 4 ⟨4231, 4247, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_269 :
    m9t05_03_evBoxOk 4 ⟨4247, 4263, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_270 :
    m9t05_03_evBoxOk 4 ⟨4263, 4279, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_271 :
    m9t05_03_evBoxOk 4 ⟨4279, 4295, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_272 :
    m9t05_03_evBoxOk 4 ⟨4295, 4311, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_273 :
    m9t05_03_evBoxOk 4 ⟨4311, 4327, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_274 :
    m9t05_03_evBoxOk 4 ⟨4327, 4343, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_275 :
    m9t05_03_evBoxOk 4 ⟨4343, 4359, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_276 :
    m9t05_03_evBoxOk 4 ⟨4359, 4375, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_277 :
    m9t05_03_evBoxOk 4 ⟨4375, 4391, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_278 :
    m9t05_03_evBoxOk 4 ⟨4391, 4407, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_279 :
    m9t05_03_evBoxOk 4 ⟨4407, 4423, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_280 :
    m9t05_03_evBoxOk 4 ⟨4423, 4439, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_281 :
    m9t05_03_evBoxOk 4 ⟨4439, 4455, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_282 :
    m9t05_03_evBoxOk 4 ⟨4455, 4471, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_283 :
    m9t05_03_evBoxOk 4 ⟨4471, 4487, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_284 :
    m9t05_03_evBoxOk 4 ⟨4487, 4503, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_285 :
    m9t05_03_evBoxOk 4 ⟨4503, 4519, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_286 :
    m9t05_03_evBoxOk 4 ⟨4519, 4535, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_287 :
    m9t05_03_evBoxOk 4 ⟨4535, 4551, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_288 :
    m9t05_03_evBoxOk 4 ⟨4551, 4567, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_289 :
    m9t05_03_evBoxOk 4 ⟨4567, 4583, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_290 :
    m9t05_03_evBoxOk 4 ⟨4583, 4599, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_291 :
    m9t05_03_evBoxOk 4 ⟨4599, 4615, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_292 :
    m9t05_03_evBoxOk 4 ⟨4615, 4631, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_293 :
    m9t05_03_evBoxOk 4 ⟨4631, 4647, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_294 :
    m9t05_03_evBoxOk 4 ⟨4647, 4663, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_295 :
    m9t05_03_evBoxOk 4 ⟨4663, 4679, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_296 :
    m9t05_03_evBoxOk 4 ⟨4679, 4695, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_297 :
    m9t05_03_evBoxOk 4 ⟨4695, 4711, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_298 :
    m9t05_03_evBoxOk 4 ⟨4711, 4727, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_299 :
    m9t05_03_evBoxOk 4 ⟨4727, 4743, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_300 :
    m9t05_03_evBoxOk 4 ⟨4743, 4759, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_301 :
    m9t05_03_evBoxOk 4 ⟨4759, 4775, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_302 :
    m9t05_03_evBoxOk 4 ⟨4775, 4791, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_303 :
    m9t05_03_evBoxOk 4 ⟨4791, 4807, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_304 :
    m9t05_03_evBoxOk 4 ⟨4807, 4823, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_305 :
    m9t05_03_evBoxOk 4 ⟨4823, 4839, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_306 :
    m9t05_03_evBoxOk 4 ⟨4839, 4855, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_307 :
    m9t05_03_evBoxOk 4 ⟨4855, 4871, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_308 :
    m9t05_03_evBoxOk 4 ⟨4871, 4887, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_309 :
    m9t05_03_evBoxOk 4 ⟨4887, 4903, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_310 :
    m9t05_03_evBoxOk 4 ⟨4903, 4919, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_311 :
    m9t05_03_evBoxOk 4 ⟨4919, 4935, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_312 :
    m9t05_03_evBoxOk 4 ⟨4935, 4951, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_313 :
    m9t05_03_evBoxOk 4 ⟨4951, 4967, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_314 :
    m9t05_03_evBoxOk 4 ⟨4967, 4983, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_315 :
    m9t05_03_evBoxOk 4 ⟨4983, 4999, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_316 :
    m9t05_03_evBoxOk 4 ⟨4999, 5015, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_317 :
    m9t05_03_evBoxOk 4 ⟨5015, 5031, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_318 :
    m9t05_03_evBoxOk 4 ⟨5031, 5047, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_319 :
    m9t05_03_evBoxOk 4 ⟨5047, 5063, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_320 :
    m9t05_03_evBoxOk 4 ⟨5063, 5079, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_321 :
    m9t05_03_evBoxOk 4 ⟨5079, 5095, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_322 :
    m9t05_03_evBoxOk 4 ⟨5095, 5111, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_323 :
    m9t05_03_evBoxOk 4 ⟨5111, 5127, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_324 :
    m9t05_03_evBoxOk 4 ⟨5127, 5143, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_325 :
    m9t05_03_evBoxOk 4 ⟨5143, 5159, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_326 :
    m9t05_03_evBoxOk 4 ⟨5159, 5175, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_327 :
    m9t05_03_evBoxOk 4 ⟨5175, 5191, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_328 :
    m9t05_03_evBoxOk 4 ⟨5191, 5207, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_329 :
    m9t05_03_evBoxOk 4 ⟨5207, 5223, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_330 :
    m9t05_03_evBoxOk 4 ⟨5223, 5239, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_331 :
    m9t05_03_evBoxOk 4 ⟨5239, 5255, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_332 :
    m9t05_03_evBoxOk 4 ⟨5255, 5271, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_333 :
    m9t05_03_evBoxOk 4 ⟨5271, 5287, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_334 :
    m9t05_03_evBoxOk 4 ⟨5287, 5303, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_335 :
    m9t05_03_evBoxOk 4 ⟨5303, 5319, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_336 :
    m9t05_03_evBoxOk 4 ⟨5319, 5335, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_337 :
    m9t05_03_evBoxOk 4 ⟨5335, 5351, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_338 :
    m9t05_03_evBoxOk 4 ⟨5351, 5367, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_339 :
    m9t05_03_evBoxOk 4 ⟨5367, 5383, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_340 :
    m9t05_03_evBoxOk 4 ⟨5383, 5399, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_341 :
    m9t05_03_evBoxOk 4 ⟨5399, 5415, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_342 :
    m9t05_03_evBoxOk 4 ⟨5415, 5431, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_343 :
    m9t05_03_evBoxOk 4 ⟨5431, 5447, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_344 :
    m9t05_03_evBoxOk 4 ⟨5447, 5463, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_345 :
    m9t05_03_evBoxOk 4 ⟨5463, 5479, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_346 :
    m9t05_03_evBoxOk 4 ⟨5479, 5495, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_347 :
    m9t05_03_evBoxOk 4 ⟨5495, 5511, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_348 :
    m9t05_03_evBoxOk 4 ⟨5511, 5527, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_349 :
    m9t05_03_evBoxOk 4 ⟨5527, 5543, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_350 :
    m9t05_03_evBoxOk 4 ⟨5543, 5559, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_351 :
    m9t05_03_evBoxOk 4 ⟨5559, 5575, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_352 :
    m9t05_03_evBoxOk 4 ⟨5575, 5591, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_353 :
    m9t05_03_evBoxOk 4 ⟨5591, 5607, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_354 :
    m9t05_03_evBoxOk 4 ⟨5607, 5623, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_355 :
    m9t05_03_evBoxOk 4 ⟨5623, 5639, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_356 :
    m9t05_03_evBoxOk 4 ⟨5639, 5655, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_357 :
    m9t05_03_evBoxOk 4 ⟨5655, 5671, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_358 :
    m9t05_03_evBoxOk 4 ⟨5671, 5687, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_359 :
    m9t05_03_evBoxOk 4 ⟨5687, 5703, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_360 :
    m9t05_03_evBoxOk 4 ⟨5703, 5719, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_361 :
    m9t05_03_evBoxOk 4 ⟨5719, 5735, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_362 :
    m9t05_03_evBoxOk 4 ⟨5735, 5751, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_363 :
    m9t05_03_evBoxOk 4 ⟨5751, 5767, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_364 :
    m9t05_03_evBoxOk 4 ⟨5767, 5783, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_365 :
    m9t05_03_evBoxOk 4 ⟨5783, 5799, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_366 :
    m9t05_03_evBoxOk 4 ⟨5799, 5831, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_367 :
    m9t05_03_evBoxOk 4 ⟨5831, 5863, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_368 :
    m9t05_03_evBoxOk 4 ⟨5863, 5895, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_369 :
    m9t05_03_evBoxOk 4 ⟨5895, 5927, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_370 :
    m9t05_03_evBoxOk 4 ⟨5927, 5959, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_371 :
    m9t05_03_evBoxOk 4 ⟨5959, 5991, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_372 :
    m9t05_03_evBoxOk 4 ⟨5991, 6023, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_373 :
    m9t05_03_evBoxOk 4 ⟨6023, 6055, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_374 :
    m9t05_03_evBoxOk 4 ⟨6055, 6087, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_375 :
    m9t05_03_evBoxOk 4 ⟨6087, 6119, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_376 :
    m9t05_03_evBoxOk 4 ⟨6119, 6151, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_377 :
    m9t05_03_evBoxOk 4 ⟨6151, 6183, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_378 :
    m9t05_03_evBoxOk 4 ⟨6183, 6215, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_379 :
    m9t05_03_evBoxOk 4 ⟨6215, 6247, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_380 :
    m9t05_03_evBoxOk 4 ⟨6247, 6279, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_381 :
    m9t05_03_evBoxOk 4 ⟨6279, 6311, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_382 :
    m9t05_03_evBoxOk 4 ⟨6311, 6343, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_383 :
    m9t05_03_evBoxOk 4 ⟨6343, 6375, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_384 :
    m9t05_03_evBoxOk 4 ⟨6375, 6407, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_385 :
    m9t05_03_evBoxOk 4 ⟨6407, 6439, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_386 :
    m9t05_03_evBoxOk 4 ⟨6439, 6471, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_387 :
    m9t05_03_evBoxOk 4 ⟨6471, 6535, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_388 :
    m9t05_03_evBoxOk 4 ⟨6535, 6599, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_389 :
    m9t05_03_evBoxOk 4 ⟨6599, 6663, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_390 :
    m9t05_03_evBoxOk 4 ⟨6663, 6727, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_391 :
    m9t05_03_evBoxOk 4 ⟨6727, 6791, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_392 :
    m9t05_03_evBoxOk 4 ⟨6791, 6855, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_393 :
    m9t05_03_evBoxOk 4 ⟨6855, 6919, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_394 :
    m9t05_03_evBoxOk 4 ⟨6919, 6983, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_395 :
    m9t05_03_evBoxOk 4 ⟨6983, 7047, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_396 :
    m9t05_03_evBoxOk 4 ⟨7047, 7111, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_397 :
    m9t05_03_evBoxOk 4 ⟨7111, 7175, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_398 :
    m9t05_03_evBoxOk 4 ⟨7175, 7239, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_399 :
    m9t05_03_evBoxOk 4 ⟨7239, 7303, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_400 :
    m9t05_03_evBoxOk 4 ⟨7303, 7367, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_401 :
    m9t05_03_evBoxOk 4 ⟨7367, 7431, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_402 :
    m9t05_03_evBoxOk 4 ⟨7431, 7495, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_403 :
    m9t05_03_evBoxOk 4 ⟨7495, 7559, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_404 :
    m9t05_03_evBoxOk 4 ⟨7559, 7687, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_405 :
    m9t05_03_evBoxOk 4 ⟨7687, 7815, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_406 :
    m9t05_03_evBoxOk 4 ⟨7815, 7943, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_407 :
    m9t05_03_evBoxOk 4 ⟨7943, 8071, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_408 :
    m9t05_03_evBoxOk 4 ⟨8071, 8199, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_409 :
    m9t05_03_evBoxOk 4 ⟨8199, 8327, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_410 :
    m9t05_03_evBoxOk 4 ⟨8327, 8455, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_411 :
    m9t05_03_evBoxOk 4 ⟨8455, 8583, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_412 :
    m9t05_03_evBoxOk 4 ⟨8583, 8711, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_413 :
    m9t05_03_evBoxOk 4 ⟨8711, 8839, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_414 :
    m9t05_03_evBoxOk 4 ⟨8839, 8967, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_415 :
    m9t05_03_evBoxOk 4 ⟨8967, 9095, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_416 :
    m9t05_03_evBoxOk 4 ⟨9095, 9223, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_417 :
    m9t05_03_evBoxOk 4 ⟨9223, 9351, 512, 15, 5, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_418 :
    m9t05_03_evBoxOk 4 ⟨9351, 9479, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_419 :
    m9t05_03_evBoxOk 4 ⟨9479, 9735, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_420 :
    m9t05_03_evBoxOk 4 ⟨9735, 9991, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_421 :
    m9t05_03_evBoxOk 4 ⟨9991, 10247, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_422 :
    m9t05_03_evBoxOk 4 ⟨10247, 10503, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_423 :
    m9t05_03_evBoxOk 4 ⟨10503, 10759, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_424 :
    m9t05_03_evBoxOk 4 ⟨10759, 11015, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_425 :
    m9t05_03_evBoxOk 4 ⟨11015, 11271, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_426 :
    m9t05_03_evBoxOk 4 ⟨11271, 11527, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_427 :
    m9t05_03_evBoxOk 4 ⟨11527, 11783, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_428 :
    m9t05_03_evBoxOk 4 ⟨11783, 12039, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_429 :
    m9t05_03_evBoxOk 4 ⟨12039, 12295, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_430 :
    m9t05_03_evBoxOk 4 ⟨12295, 12551, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_431 :
    m9t05_03_evBoxOk 4 ⟨12551, 12807, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_432 :
    m9t05_03_evBoxOk 4 ⟨12807, 13063, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_433 :
    m9t05_03_evBoxOk 4 ⟨13063, 13575, 512, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_434 :
    m9t05_03_evBoxOk 4 ⟨13575, 14087, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_435 :
    m9t05_03_evBoxOk 4 ⟨14087, 14599, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_436 :
    m9t05_03_evBoxOk 4 ⟨14599, 15111, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_437 :
    m9t05_03_evBoxOk 4 ⟨15111, 15623, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_438 :
    m9t05_03_evBoxOk 4 ⟨15623, 16135, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_439 :
    m9t05_03_evBoxOk 4 ⟨16135, 16647, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_440 :
    m9t05_03_evBoxOk 4 ⟨16647, 17159, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_441 :
    m9t05_03_evBoxOk 4 ⟨17159, 17671, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_442 :
    m9t05_03_evBoxOk 4 ⟨17671, 18183, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_443 :
    m9t05_03_evBoxOk 4 ⟨18183, 18695, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_444 :
    m9t05_03_evBoxOk 4 ⟨18695, 19207, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_445 :
    m9t05_03_evBoxOk 4 ⟨19207, 19719, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_446 :
    m9t05_03_evBoxOk 4 ⟨19719, 20231, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_447 :
    m9t05_03_evBoxOk 4 ⟨20231, 20743, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_448 :
    m9t05_03_evBoxOk 4 ⟨20743, 21255, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_449 :
    m9t05_03_evBoxOk 4 ⟨21255, 21767, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_450 :
    m9t05_03_evBoxOk 4 ⟨21767, 22791, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_451 :
    m9t05_03_evBoxOk 4 ⟨45582, 47367, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_452 :
    m9t05_03_evBoxOk 4 ⟨47367, 49152, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_03_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      2843 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      5 1 (m9t05_03_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_59 <|
  hr
private theorem m9t05_03_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      3231 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      2843 512 (m9t05_03_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_119 <|
  hr
private theorem m9t05_03_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      3711 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      3231 512 (m9t05_03_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_179 <|
  hr
private theorem m9t05_03_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      3999 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      3711 512 (m9t05_03_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_239 <|
  hr
private theorem m9t05_03_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      4743 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      3999 512 (m9t05_03_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_299 <|
  hr
private theorem m9t05_03_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      5703 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      4743 512 (m9t05_03_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_359 <|
  hr
private theorem m9t05_03_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      9735 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      5703 512 (m9t05_03_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_419 <|
  hr
private theorem m9t05_03_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      9735 512 m9t05_03_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_03_ev4_452 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t05_03_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_m11 m9t05_03_m12 m9t05_03_m22
      m9t05_03_m11Col m9t05_03_m12Col m9t05_03_m22Col
      m9t05_03_hsI m9t05_03_hσI m9t05_03_heI
      4 48 1
      5 1 m9t05_03_ev4_boxes = true :=
  m9t05_03_ev4_ok_s0 <|
  m9t05_03_ev4_ok_s1 <|
  m9t05_03_ev4_ok_s2 <|
  m9t05_03_ev4_ok_s3 <|
  m9t05_03_ev4_ok_s4 <|
  m9t05_03_ev4_ok_s5 <|
  m9t05_03_ev4_ok_s6 <|
  m9t05_03_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
