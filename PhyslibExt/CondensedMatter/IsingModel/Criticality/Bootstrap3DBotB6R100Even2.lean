/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R100Core

/-!
# Mixed Even Chunk 2 for `[0.517,0.5177]x[1.3965,1.397]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6r1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_00_ev4_0 :
    b6r1_00_evBoxOk 4 ⟨1280, 1281, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_1 :
    b6r1_00_evBoxOk 4 ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_2 :
    b6r1_00_evBoxOk 4 ⟨641, 642, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_3 :
    b6r1_00_evBoxOk 4 ⟨642, 643, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_4 :
    b6r1_00_evBoxOk 4 ⟨643, 644, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_5 :
    b6r1_00_evBoxOk 4 ⟨644, 645, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_6 :
    b6r1_00_evBoxOk 4 ⟨1290, 1291, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_7 :
    b6r1_00_evBoxOk 4 ⟨1291, 1292, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_8 :
    b6r1_00_evBoxOk 4 ⟨1292, 1293, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_9 :
    b6r1_00_evBoxOk 4 ⟨1293, 1294, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_10 :
    b6r1_00_evBoxOk 4 ⟨1294, 1295, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_11 :
    b6r1_00_evBoxOk 4 ⟨1295, 1296, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_12 :
    b6r1_00_evBoxOk 4 ⟨2592, 2593, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_13 :
    b6r1_00_evBoxOk 4 ⟨2593, 2594, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_14 :
    b6r1_00_evBoxOk 4 ⟨2594, 2595, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_15 :
    b6r1_00_evBoxOk 4 ⟨2595, 2596, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_16 :
    b6r1_00_evBoxOk 4 ⟨2596, 2597, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_17 :
    b6r1_00_evBoxOk 4 ⟨2597, 2598, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_18 :
    b6r1_00_evBoxOk 4 ⟨2598, 2599, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_19 :
    b6r1_00_evBoxOk 4 ⟨2599, 2600, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_20 :
    b6r1_00_evBoxOk 4 ⟨2600, 2601, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_21 :
    b6r1_00_evBoxOk 4 ⟨2601, 2603, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_22 :
    b6r1_00_evBoxOk 4 ⟨2603, 2605, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_23 :
    b6r1_00_evBoxOk 4 ⟨2605, 2607, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_24 :
    b6r1_00_evBoxOk 4 ⟨2607, 2609, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_25 :
    b6r1_00_evBoxOk 4 ⟨2609, 2611, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_26 :
    b6r1_00_evBoxOk 4 ⟨2611, 2615, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_27 :
    b6r1_00_evBoxOk 4 ⟨2615, 2619, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_28 :
    b6r1_00_evBoxOk 4 ⟨2619, 2623, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_29 :
    b6r1_00_evBoxOk 4 ⟨2623, 2627, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_30 :
    b6r1_00_evBoxOk 4 ⟨2627, 2631, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_31 :
    b6r1_00_evBoxOk 4 ⟨2631, 2635, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_32 :
    b6r1_00_evBoxOk 4 ⟨2635, 2643, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_33 :
    b6r1_00_evBoxOk 4 ⟨2643, 2651, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_34 :
    b6r1_00_evBoxOk 4 ⟨2651, 2659, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_35 :
    b6r1_00_evBoxOk 4 ⟨2659, 2667, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_36 :
    b6r1_00_evBoxOk 4 ⟨2667, 2675, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_37 :
    b6r1_00_evBoxOk 4 ⟨2675, 2683, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_38 :
    b6r1_00_evBoxOk 4 ⟨2683, 2691, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_39 :
    b6r1_00_evBoxOk 4 ⟨2691, 2699, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_40 :
    b6r1_00_evBoxOk 4 ⟨2699, 2707, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_41 :
    b6r1_00_evBoxOk 4 ⟨2707, 2715, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_42 :
    b6r1_00_evBoxOk 4 ⟨2715, 2723, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_43 :
    b6r1_00_evBoxOk 4 ⟨2723, 2731, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_44 :
    b6r1_00_evBoxOk 4 ⟨2731, 2739, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_45 :
    b6r1_00_evBoxOk 4 ⟨2739, 2743, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_46 :
    b6r1_00_evBoxOk 4 ⟨2743, 2747, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_47 :
    b6r1_00_evBoxOk 4 ⟨2747, 2751, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_48 :
    b6r1_00_evBoxOk 4 ⟨2751, 2755, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_49 :
    b6r1_00_evBoxOk 4 ⟨2755, 2759, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_50 :
    b6r1_00_evBoxOk 4 ⟨2759, 2763, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_51 :
    b6r1_00_evBoxOk 4 ⟨2763, 2767, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_52 :
    b6r1_00_evBoxOk 4 ⟨2767, 2771, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_53 :
    b6r1_00_evBoxOk 4 ⟨2771, 2775, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_54 :
    b6r1_00_evBoxOk 4 ⟨2775, 2779, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_55 :
    b6r1_00_evBoxOk 4 ⟨2779, 2783, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_56 :
    b6r1_00_evBoxOk 4 ⟨2783, 2787, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_57 :
    b6r1_00_evBoxOk 4 ⟨2787, 2791, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_58 :
    b6r1_00_evBoxOk 4 ⟨2791, 2795, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_59 :
    b6r1_00_evBoxOk 4 ⟨2795, 2799, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_60 :
    b6r1_00_evBoxOk 4 ⟨2799, 2803, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_61 :
    b6r1_00_evBoxOk 4 ⟨2803, 2807, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_62 :
    b6r1_00_evBoxOk 4 ⟨2807, 2811, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_63 :
    b6r1_00_evBoxOk 4 ⟨2811, 2815, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_64 :
    b6r1_00_evBoxOk 4 ⟨2815, 2819, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_65 :
    b6r1_00_evBoxOk 4 ⟨2819, 2823, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_66 :
    b6r1_00_evBoxOk 4 ⟨2823, 2827, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_67 :
    b6r1_00_evBoxOk 4 ⟨2827, 2831, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_68 :
    b6r1_00_evBoxOk 4 ⟨2831, 2835, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_69 :
    b6r1_00_evBoxOk 4 ⟨2835, 2839, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_70 :
    b6r1_00_evBoxOk 4 ⟨2839, 2843, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_71 :
    b6r1_00_evBoxOk 4 ⟨2843, 2847, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_72 :
    b6r1_00_evBoxOk 4 ⟨2847, 2851, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_73 :
    b6r1_00_evBoxOk 4 ⟨2851, 2855, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_74 :
    b6r1_00_evBoxOk 4 ⟨2855, 2859, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_75 :
    b6r1_00_evBoxOk 4 ⟨2859, 2863, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_76 :
    b6r1_00_evBoxOk 4 ⟨2863, 2867, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_77 :
    b6r1_00_evBoxOk 4 ⟨2867, 2871, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_78 :
    b6r1_00_evBoxOk 4 ⟨2871, 2875, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_79 :
    b6r1_00_evBoxOk 4 ⟨2875, 2879, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_80 :
    b6r1_00_evBoxOk 4 ⟨2879, 2883, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_81 :
    b6r1_00_evBoxOk 4 ⟨2883, 2887, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_82 :
    b6r1_00_evBoxOk 4 ⟨2887, 2891, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_83 :
    b6r1_00_evBoxOk 4 ⟨2891, 2895, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_84 :
    b6r1_00_evBoxOk 4 ⟨2895, 2899, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_85 :
    b6r1_00_evBoxOk 4 ⟨2899, 2903, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_86 :
    b6r1_00_evBoxOk 4 ⟨2903, 2911, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_87 :
    b6r1_00_evBoxOk 4 ⟨2911, 2919, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_88 :
    b6r1_00_evBoxOk 4 ⟨2919, 2927, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_89 :
    b6r1_00_evBoxOk 4 ⟨2927, 2935, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_90 :
    b6r1_00_evBoxOk 4 ⟨2935, 2943, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_91 :
    b6r1_00_evBoxOk 4 ⟨2943, 2951, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_92 :
    b6r1_00_evBoxOk 4 ⟨2951, 2959, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_93 :
    b6r1_00_evBoxOk 4 ⟨2959, 2967, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_94 :
    b6r1_00_evBoxOk 4 ⟨2967, 2975, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_95 :
    b6r1_00_evBoxOk 4 ⟨2975, 2983, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_96 :
    b6r1_00_evBoxOk 4 ⟨2983, 2991, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_97 :
    b6r1_00_evBoxOk 4 ⟨2991, 2999, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_98 :
    b6r1_00_evBoxOk 4 ⟨2999, 3007, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_99 :
    b6r1_00_evBoxOk 4 ⟨3007, 3015, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_100 :
    b6r1_00_evBoxOk 4 ⟨3015, 3023, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_101 :
    b6r1_00_evBoxOk 4 ⟨3023, 3031, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_102 :
    b6r1_00_evBoxOk 4 ⟨3031, 3039, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_103 :
    b6r1_00_evBoxOk 4 ⟨3039, 3047, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_104 :
    b6r1_00_evBoxOk 4 ⟨3047, 3055, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_105 :
    b6r1_00_evBoxOk 4 ⟨3055, 3063, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_106 :
    b6r1_00_evBoxOk 4 ⟨3063, 3071, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_107 :
    b6r1_00_evBoxOk 4 ⟨3071, 3079, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_108 :
    b6r1_00_evBoxOk 4 ⟨3079, 3087, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_109 :
    b6r1_00_evBoxOk 4 ⟨3087, 3095, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_110 :
    b6r1_00_evBoxOk 4 ⟨3095, 3103, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_111 :
    b6r1_00_evBoxOk 4 ⟨3103, 3111, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_112 :
    b6r1_00_evBoxOk 4 ⟨3111, 3127, 512, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_113 :
    b6r1_00_evBoxOk 4 ⟨3127, 3143, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_114 :
    b6r1_00_evBoxOk 4 ⟨3143, 3159, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_115 :
    b6r1_00_evBoxOk 4 ⟨3159, 3175, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_116 :
    b6r1_00_evBoxOk 4 ⟨3175, 3191, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_117 :
    b6r1_00_evBoxOk 4 ⟨3191, 3207, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_118 :
    b6r1_00_evBoxOk 4 ⟨3207, 3223, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_119 :
    b6r1_00_evBoxOk 4 ⟨3223, 3239, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_120 :
    b6r1_00_evBoxOk 4 ⟨3239, 3255, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_121 :
    b6r1_00_evBoxOk 4 ⟨3255, 3271, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_122 :
    b6r1_00_evBoxOk 4 ⟨3271, 3287, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_123 :
    b6r1_00_evBoxOk 4 ⟨3287, 3303, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_124 :
    b6r1_00_evBoxOk 4 ⟨3303, 3319, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_125 :
    b6r1_00_evBoxOk 4 ⟨3319, 3335, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_126 :
    b6r1_00_evBoxOk 4 ⟨3335, 3351, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_127 :
    b6r1_00_evBoxOk 4 ⟨3351, 3367, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_128 :
    b6r1_00_evBoxOk 4 ⟨3367, 3383, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_129 :
    b6r1_00_evBoxOk 4 ⟨3383, 3399, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_130 :
    b6r1_00_evBoxOk 4 ⟨3399, 3415, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_131 :
    b6r1_00_evBoxOk 4 ⟨3415, 3431, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_132 :
    b6r1_00_evBoxOk 4 ⟨3431, 3447, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_133 :
    b6r1_00_evBoxOk 4 ⟨3447, 3463, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_134 :
    b6r1_00_evBoxOk 4 ⟨3463, 3479, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_135 :
    b6r1_00_evBoxOk 4 ⟨3479, 3495, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_136 :
    b6r1_00_evBoxOk 4 ⟨3495, 3511, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_137 :
    b6r1_00_evBoxOk 4 ⟨3511, 3527, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_138 :
    b6r1_00_evBoxOk 4 ⟨3527, 3543, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_139 :
    b6r1_00_evBoxOk 4 ⟨3543, 3559, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_140 :
    b6r1_00_evBoxOk 4 ⟨3559, 3567, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_141 :
    b6r1_00_evBoxOk 4 ⟨3567, 3575, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_142 :
    b6r1_00_evBoxOk 4 ⟨3575, 3583, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_143 :
    b6r1_00_evBoxOk 4 ⟨3583, 3591, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_144 :
    b6r1_00_evBoxOk 4 ⟨3591, 3599, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_145 :
    b6r1_00_evBoxOk 4 ⟨3599, 3607, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_146 :
    b6r1_00_evBoxOk 4 ⟨3607, 3615, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_147 :
    b6r1_00_evBoxOk 4 ⟨3615, 3623, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_148 :
    b6r1_00_evBoxOk 4 ⟨3623, 3631, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_149 :
    b6r1_00_evBoxOk 4 ⟨3631, 3639, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_150 :
    b6r1_00_evBoxOk 4 ⟨3639, 3647, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_151 :
    b6r1_00_evBoxOk 4 ⟨3647, 3655, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_152 :
    b6r1_00_evBoxOk 4 ⟨3655, 3663, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_153 :
    b6r1_00_evBoxOk 4 ⟨3663, 3671, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_154 :
    b6r1_00_evBoxOk 4 ⟨3671, 3679, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_155 :
    b6r1_00_evBoxOk 4 ⟨3679, 3687, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_156 :
    b6r1_00_evBoxOk 4 ⟨3687, 3695, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_157 :
    b6r1_00_evBoxOk 4 ⟨3695, 3703, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_158 :
    b6r1_00_evBoxOk 4 ⟨3703, 3711, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_159 :
    b6r1_00_evBoxOk 4 ⟨3711, 3719, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_160 :
    b6r1_00_evBoxOk 4 ⟨3719, 3727, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_161 :
    b6r1_00_evBoxOk 4 ⟨3727, 3735, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_162 :
    b6r1_00_evBoxOk 4 ⟨3735, 3743, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_163 :
    b6r1_00_evBoxOk 4 ⟨3743, 3751, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_164 :
    b6r1_00_evBoxOk 4 ⟨3751, 3759, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_165 :
    b6r1_00_evBoxOk 4 ⟨3759, 3767, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_166 :
    b6r1_00_evBoxOk 4 ⟨3767, 3775, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_167 :
    b6r1_00_evBoxOk 4 ⟨3775, 3783, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_168 :
    b6r1_00_evBoxOk 4 ⟨3783, 3791, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_169 :
    b6r1_00_evBoxOk 4 ⟨3791, 3799, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_170 :
    b6r1_00_evBoxOk 4 ⟨3799, 3807, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_171 :
    b6r1_00_evBoxOk 4 ⟨3807, 3811, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_172 :
    b6r1_00_evBoxOk 4 ⟨3811, 3815, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_173 :
    b6r1_00_evBoxOk 4 ⟨3815, 3819, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_174 :
    b6r1_00_evBoxOk 4 ⟨3819, 3823, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_175 :
    b6r1_00_evBoxOk 4 ⟨3823, 3827, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_176 :
    b6r1_00_evBoxOk 4 ⟨3827, 3831, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_177 :
    b6r1_00_evBoxOk 4 ⟨3831, 3835, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_178 :
    b6r1_00_evBoxOk 4 ⟨3835, 3839, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_179 :
    b6r1_00_evBoxOk 4 ⟨3839, 3843, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_180 :
    b6r1_00_evBoxOk 4 ⟨3843, 3847, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_181 :
    b6r1_00_evBoxOk 4 ⟨3847, 3851, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_182 :
    b6r1_00_evBoxOk 4 ⟨3851, 3855, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_183 :
    b6r1_00_evBoxOk 4 ⟨3855, 3859, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_184 :
    b6r1_00_evBoxOk 4 ⟨3859, 3863, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_185 :
    b6r1_00_evBoxOk 4 ⟨3863, 3867, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_186 :
    b6r1_00_evBoxOk 4 ⟨3867, 3871, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_187 :
    b6r1_00_evBoxOk 4 ⟨3871, 3875, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_188 :
    b6r1_00_evBoxOk 4 ⟨3875, 3879, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_189 :
    b6r1_00_evBoxOk 4 ⟨3879, 3883, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_190 :
    b6r1_00_evBoxOk 4 ⟨3883, 3887, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_191 :
    b6r1_00_evBoxOk 4 ⟨3887, 3891, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_192 :
    b6r1_00_evBoxOk 4 ⟨3891, 3895, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_193 :
    b6r1_00_evBoxOk 4 ⟨3895, 3899, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_194 :
    b6r1_00_evBoxOk 4 ⟨3899, 3903, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_195 :
    b6r1_00_evBoxOk 4 ⟨3903, 3907, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_196 :
    b6r1_00_evBoxOk 4 ⟨3907, 3911, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_197 :
    b6r1_00_evBoxOk 4 ⟨3911, 3915, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_198 :
    b6r1_00_evBoxOk 4 ⟨3915, 3919, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_199 :
    b6r1_00_evBoxOk 4 ⟨3919, 3923, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_200 :
    b6r1_00_evBoxOk 4 ⟨3923, 3927, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_201 :
    b6r1_00_evBoxOk 4 ⟨3927, 3931, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_202 :
    b6r1_00_evBoxOk 4 ⟨3931, 3935, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_203 :
    b6r1_00_evBoxOk 4 ⟨3935, 3939, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_204 :
    b6r1_00_evBoxOk 4 ⟨3939, 3943, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_205 :
    b6r1_00_evBoxOk 4 ⟨3943, 3947, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_206 :
    b6r1_00_evBoxOk 4 ⟨3947, 3951, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_207 :
    b6r1_00_evBoxOk 4 ⟨3951, 3955, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_208 :
    b6r1_00_evBoxOk 4 ⟨3955, 3959, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_209 :
    b6r1_00_evBoxOk 4 ⟨3959, 3963, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_210 :
    b6r1_00_evBoxOk 4 ⟨3963, 3967, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_211 :
    b6r1_00_evBoxOk 4 ⟨3967, 3971, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_212 :
    b6r1_00_evBoxOk 4 ⟨3971, 3975, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_213 :
    b6r1_00_evBoxOk 4 ⟨3975, 3979, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_214 :
    b6r1_00_evBoxOk 4 ⟨3979, 3983, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_215 :
    b6r1_00_evBoxOk 4 ⟨3983, 3987, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_216 :
    b6r1_00_evBoxOk 4 ⟨3987, 3991, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_217 :
    b6r1_00_evBoxOk 4 ⟨3991, 3995, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_218 :
    b6r1_00_evBoxOk 4 ⟨3995, 3999, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_219 :
    b6r1_00_evBoxOk 4 ⟨3999, 4003, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_220 :
    b6r1_00_evBoxOk 4 ⟨4003, 4007, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_221 :
    b6r1_00_evBoxOk 4 ⟨4007, 4011, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_222 :
    b6r1_00_evBoxOk 4 ⟨4011, 4015, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_223 :
    b6r1_00_evBoxOk 4 ⟨4015, 4019, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_224 :
    b6r1_00_evBoxOk 4 ⟨4019, 4023, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_225 :
    b6r1_00_evBoxOk 4 ⟨4023, 4027, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_226 :
    b6r1_00_evBoxOk 4 ⟨4027, 4031, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_227 :
    b6r1_00_evBoxOk 4 ⟨4031, 4035, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_228 :
    b6r1_00_evBoxOk 4 ⟨4035, 4039, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_229 :
    b6r1_00_evBoxOk 4 ⟨4039, 4043, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_230 :
    b6r1_00_evBoxOk 4 ⟨4043, 4047, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_231 :
    b6r1_00_evBoxOk 4 ⟨4047, 4051, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_232 :
    b6r1_00_evBoxOk 4 ⟨4051, 4055, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_233 :
    b6r1_00_evBoxOk 4 ⟨4055, 4059, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_234 :
    b6r1_00_evBoxOk 4 ⟨4059, 4063, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_235 :
    b6r1_00_evBoxOk 4 ⟨4063, 4067, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_236 :
    b6r1_00_evBoxOk 4 ⟨4067, 4071, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_237 :
    b6r1_00_evBoxOk 4 ⟨4071, 4075, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_238 :
    b6r1_00_evBoxOk 4 ⟨4075, 4079, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_239 :
    b6r1_00_evBoxOk 4 ⟨4079, 4083, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_240 :
    b6r1_00_evBoxOk 4 ⟨4083, 4087, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_241 :
    b6r1_00_evBoxOk 4 ⟨4087, 4091, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_242 :
    b6r1_00_evBoxOk 4 ⟨4091, 4095, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_243 :
    b6r1_00_evBoxOk 4 ⟨4095, 4099, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_244 :
    b6r1_00_evBoxOk 4 ⟨4099, 4103, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_245 :
    b6r1_00_evBoxOk 4 ⟨4103, 4107, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_246 :
    b6r1_00_evBoxOk 4 ⟨4107, 4111, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_247 :
    b6r1_00_evBoxOk 4 ⟨4111, 4115, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_248 :
    b6r1_00_evBoxOk 4 ⟨4115, 4123, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_249 :
    b6r1_00_evBoxOk 4 ⟨4123, 4131, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_250 :
    b6r1_00_evBoxOk 4 ⟨4131, 4139, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_251 :
    b6r1_00_evBoxOk 4 ⟨4139, 4147, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_252 :
    b6r1_00_evBoxOk 4 ⟨4147, 4155, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_253 :
    b6r1_00_evBoxOk 4 ⟨4155, 4163, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_254 :
    b6r1_00_evBoxOk 4 ⟨4163, 4171, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_255 :
    b6r1_00_evBoxOk 4 ⟨4171, 4179, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_256 :
    b6r1_00_evBoxOk 4 ⟨4179, 4187, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_257 :
    b6r1_00_evBoxOk 4 ⟨4187, 4195, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_258 :
    b6r1_00_evBoxOk 4 ⟨4195, 4203, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_259 :
    b6r1_00_evBoxOk 4 ⟨4203, 4211, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_260 :
    b6r1_00_evBoxOk 4 ⟨4211, 4219, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_261 :
    b6r1_00_evBoxOk 4 ⟨4219, 4227, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_262 :
    b6r1_00_evBoxOk 4 ⟨4227, 4235, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_263 :
    b6r1_00_evBoxOk 4 ⟨4235, 4243, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_264 :
    b6r1_00_evBoxOk 4 ⟨4243, 4251, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_265 :
    b6r1_00_evBoxOk 4 ⟨4251, 4259, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_266 :
    b6r1_00_evBoxOk 4 ⟨4259, 4267, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_267 :
    b6r1_00_evBoxOk 4 ⟨4267, 4275, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_268 :
    b6r1_00_evBoxOk 4 ⟨4275, 4283, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_269 :
    b6r1_00_evBoxOk 4 ⟨4283, 4291, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_270 :
    b6r1_00_evBoxOk 4 ⟨4291, 4299, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_271 :
    b6r1_00_evBoxOk 4 ⟨4299, 4307, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_272 :
    b6r1_00_evBoxOk 4 ⟨4307, 4315, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_273 :
    b6r1_00_evBoxOk 4 ⟨4315, 4323, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_274 :
    b6r1_00_evBoxOk 4 ⟨4323, 4331, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_275 :
    b6r1_00_evBoxOk 4 ⟨4331, 4347, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_276 :
    b6r1_00_evBoxOk 4 ⟨4347, 4363, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_277 :
    b6r1_00_evBoxOk 4 ⟨4363, 4379, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_278 :
    b6r1_00_evBoxOk 4 ⟨4379, 4395, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_279 :
    b6r1_00_evBoxOk 4 ⟨4395, 4411, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_280 :
    b6r1_00_evBoxOk 4 ⟨4411, 4427, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_281 :
    b6r1_00_evBoxOk 4 ⟨4427, 4443, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_282 :
    b6r1_00_evBoxOk 4 ⟨4443, 4459, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_283 :
    b6r1_00_evBoxOk 4 ⟨4459, 4475, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_284 :
    b6r1_00_evBoxOk 4 ⟨4475, 4491, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_285 :
    b6r1_00_evBoxOk 4 ⟨4491, 4507, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_286 :
    b6r1_00_evBoxOk 4 ⟨4507, 4523, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_287 :
    b6r1_00_evBoxOk 4 ⟨4523, 4539, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_288 :
    b6r1_00_evBoxOk 4 ⟨4539, 4555, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_289 :
    b6r1_00_evBoxOk 4 ⟨4555, 4571, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_290 :
    b6r1_00_evBoxOk 4 ⟨4571, 4587, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_291 :
    b6r1_00_evBoxOk 4 ⟨4587, 4603, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_292 :
    b6r1_00_evBoxOk 4 ⟨4603, 4619, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_293 :
    b6r1_00_evBoxOk 4 ⟨4619, 4635, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_294 :
    b6r1_00_evBoxOk 4 ⟨4635, 4651, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_295 :
    b6r1_00_evBoxOk 4 ⟨4651, 4667, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_296 :
    b6r1_00_evBoxOk 4 ⟨4667, 4683, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_297 :
    b6r1_00_evBoxOk 4 ⟨4683, 4699, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_298 :
    b6r1_00_evBoxOk 4 ⟨4699, 4715, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_299 :
    b6r1_00_evBoxOk 4 ⟨4715, 4731, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_300 :
    b6r1_00_evBoxOk 4 ⟨4731, 4747, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_301 :
    b6r1_00_evBoxOk 4 ⟨4747, 4763, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_302 :
    b6r1_00_evBoxOk 4 ⟨4763, 4779, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_303 :
    b6r1_00_evBoxOk 4 ⟨4779, 4795, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_304 :
    b6r1_00_evBoxOk 4 ⟨4795, 4811, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_305 :
    b6r1_00_evBoxOk 4 ⟨4811, 4827, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_306 :
    b6r1_00_evBoxOk 4 ⟨4827, 4843, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_307 :
    b6r1_00_evBoxOk 4 ⟨4843, 4859, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_308 :
    b6r1_00_evBoxOk 4 ⟨4859, 4875, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_309 :
    b6r1_00_evBoxOk 4 ⟨4875, 4891, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_310 :
    b6r1_00_evBoxOk 4 ⟨4891, 4907, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_311 :
    b6r1_00_evBoxOk 4 ⟨4907, 4923, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_312 :
    b6r1_00_evBoxOk 4 ⟨4923, 4939, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_313 :
    b6r1_00_evBoxOk 4 ⟨4939, 4955, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_314 :
    b6r1_00_evBoxOk 4 ⟨4955, 4971, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_315 :
    b6r1_00_evBoxOk 4 ⟨4971, 4987, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_316 :
    b6r1_00_evBoxOk 4 ⟨4987, 5003, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_317 :
    b6r1_00_evBoxOk 4 ⟨5003, 5019, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_318 :
    b6r1_00_evBoxOk 4 ⟨5019, 5035, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_319 :
    b6r1_00_evBoxOk 4 ⟨5035, 5051, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_320 :
    b6r1_00_evBoxOk 4 ⟨5051, 5067, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_321 :
    b6r1_00_evBoxOk 4 ⟨5067, 5083, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_322 :
    b6r1_00_evBoxOk 4 ⟨5083, 5099, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_323 :
    b6r1_00_evBoxOk 4 ⟨5099, 5115, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_324 :
    b6r1_00_evBoxOk 4 ⟨5115, 5131, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_325 :
    b6r1_00_evBoxOk 4 ⟨5131, 5147, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_326 :
    b6r1_00_evBoxOk 4 ⟨5147, 5163, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_327 :
    b6r1_00_evBoxOk 4 ⟨5163, 5179, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_328 :
    b6r1_00_evBoxOk 4 ⟨5179, 5187, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_329 :
    b6r1_00_evBoxOk 4 ⟨5187, 5195, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_330 :
    b6r1_00_evBoxOk 4 ⟨5195, 5203, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_331 :
    b6r1_00_evBoxOk 4 ⟨5203, 5211, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_332 :
    b6r1_00_evBoxOk 4 ⟨5211, 5219, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_333 :
    b6r1_00_evBoxOk 4 ⟨5219, 5227, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_334 :
    b6r1_00_evBoxOk 4 ⟨5227, 5235, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_335 :
    b6r1_00_evBoxOk 4 ⟨5235, 5243, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_336 :
    b6r1_00_evBoxOk 4 ⟨5243, 5251, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_337 :
    b6r1_00_evBoxOk 4 ⟨5251, 5259, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_338 :
    b6r1_00_evBoxOk 4 ⟨5259, 5267, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_339 :
    b6r1_00_evBoxOk 4 ⟨5267, 5275, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_340 :
    b6r1_00_evBoxOk 4 ⟨5275, 5283, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_341 :
    b6r1_00_evBoxOk 4 ⟨5283, 5291, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_342 :
    b6r1_00_evBoxOk 4 ⟨5291, 5299, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_343 :
    b6r1_00_evBoxOk 4 ⟨5299, 5307, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_344 :
    b6r1_00_evBoxOk 4 ⟨5307, 5315, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_345 :
    b6r1_00_evBoxOk 4 ⟨5315, 5323, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_346 :
    b6r1_00_evBoxOk 4 ⟨5323, 5331, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_347 :
    b6r1_00_evBoxOk 4 ⟨5331, 5339, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_348 :
    b6r1_00_evBoxOk 4 ⟨5339, 5347, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_349 :
    b6r1_00_evBoxOk 4 ⟨5347, 5355, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_350 :
    b6r1_00_evBoxOk 4 ⟨5355, 5363, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_351 :
    b6r1_00_evBoxOk 4 ⟨5363, 5371, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_352 :
    b6r1_00_evBoxOk 4 ⟨5371, 5379, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_353 :
    b6r1_00_evBoxOk 4 ⟨5379, 5387, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_354 :
    b6r1_00_evBoxOk 4 ⟨5387, 5395, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_355 :
    b6r1_00_evBoxOk 4 ⟨5395, 5403, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_356 :
    b6r1_00_evBoxOk 4 ⟨5403, 5411, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_357 :
    b6r1_00_evBoxOk 4 ⟨5411, 5419, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_358 :
    b6r1_00_evBoxOk 4 ⟨5419, 5427, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_359 :
    b6r1_00_evBoxOk 4 ⟨5427, 5435, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_360 :
    b6r1_00_evBoxOk 4 ⟨5435, 5443, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_361 :
    b6r1_00_evBoxOk 4 ⟨5443, 5451, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_362 :
    b6r1_00_evBoxOk 4 ⟨5451, 5459, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_363 :
    b6r1_00_evBoxOk 4 ⟨5459, 5467, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_364 :
    b6r1_00_evBoxOk 4 ⟨5467, 5475, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_365 :
    b6r1_00_evBoxOk 4 ⟨5475, 5483, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_366 :
    b6r1_00_evBoxOk 4 ⟨5483, 5491, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_367 :
    b6r1_00_evBoxOk 4 ⟨5491, 5499, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_368 :
    b6r1_00_evBoxOk 4 ⟨5499, 5507, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_369 :
    b6r1_00_evBoxOk 4 ⟨5507, 5515, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_370 :
    b6r1_00_evBoxOk 4 ⟨5515, 5531, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_371 :
    b6r1_00_evBoxOk 4 ⟨5531, 5547, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_372 :
    b6r1_00_evBoxOk 4 ⟨5547, 5563, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_373 :
    b6r1_00_evBoxOk 4 ⟨5563, 5579, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_374 :
    b6r1_00_evBoxOk 4 ⟨5579, 5595, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_375 :
    b6r1_00_evBoxOk 4 ⟨5595, 5611, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_376 :
    b6r1_00_evBoxOk 4 ⟨5611, 5627, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_377 :
    b6r1_00_evBoxOk 4 ⟨5627, 5643, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_378 :
    b6r1_00_evBoxOk 4 ⟨5643, 5659, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_379 :
    b6r1_00_evBoxOk 4 ⟨5659, 5675, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_380 :
    b6r1_00_evBoxOk 4 ⟨5675, 5691, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_381 :
    b6r1_00_evBoxOk 4 ⟨5691, 5707, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_382 :
    b6r1_00_evBoxOk 4 ⟨5707, 5723, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_383 :
    b6r1_00_evBoxOk 4 ⟨5723, 5739, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_384 :
    b6r1_00_evBoxOk 4 ⟨5739, 5755, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_385 :
    b6r1_00_evBoxOk 4 ⟨5755, 5787, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_386 :
    b6r1_00_evBoxOk 4 ⟨5787, 5819, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_387 :
    b6r1_00_evBoxOk 4 ⟨5819, 5851, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_388 :
    b6r1_00_evBoxOk 4 ⟨5851, 5883, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_389 :
    b6r1_00_evBoxOk 4 ⟨5883, 5915, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_390 :
    b6r1_00_evBoxOk 4 ⟨5915, 5947, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_391 :
    b6r1_00_evBoxOk 4 ⟨5947, 5979, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_392 :
    b6r1_00_evBoxOk 4 ⟨5979, 6011, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_393 :
    b6r1_00_evBoxOk 4 ⟨6011, 6043, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_394 :
    b6r1_00_evBoxOk 4 ⟨6043, 6075, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_395 :
    b6r1_00_evBoxOk 4 ⟨6075, 6107, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_396 :
    b6r1_00_evBoxOk 4 ⟨6107, 6139, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_397 :
    b6r1_00_evBoxOk 4 ⟨6139, 6171, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_398 :
    b6r1_00_evBoxOk 4 ⟨6171, 6203, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_399 :
    b6r1_00_evBoxOk 4 ⟨6203, 6235, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_400 :
    b6r1_00_evBoxOk 4 ⟨6235, 6299, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_401 :
    b6r1_00_evBoxOk 4 ⟨6299, 6363, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_402 :
    b6r1_00_evBoxOk 4 ⟨6363, 6427, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_403 :
    b6r1_00_evBoxOk 4 ⟨6427, 6491, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_404 :
    b6r1_00_evBoxOk 4 ⟨6491, 6555, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_405 :
    b6r1_00_evBoxOk 4 ⟨6555, 6619, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_406 :
    b6r1_00_evBoxOk 4 ⟨6619, 6683, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_407 :
    b6r1_00_evBoxOk 4 ⟨6683, 6747, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_408 :
    b6r1_00_evBoxOk 4 ⟨6747, 6811, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_409 :
    b6r1_00_evBoxOk 4 ⟨6811, 6875, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_410 :
    b6r1_00_evBoxOk 4 ⟨6875, 6939, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_411 :
    b6r1_00_evBoxOk 4 ⟨6939, 7003, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_412 :
    b6r1_00_evBoxOk 4 ⟨7003, 7067, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_413 :
    b6r1_00_evBoxOk 4 ⟨7067, 7131, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_414 :
    b6r1_00_evBoxOk 4 ⟨7131, 7195, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_415 :
    b6r1_00_evBoxOk 4 ⟨7195, 7323, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_416 :
    b6r1_00_evBoxOk 4 ⟨7323, 7451, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_417 :
    b6r1_00_evBoxOk 4 ⟨7451, 7579, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_418 :
    b6r1_00_evBoxOk 4 ⟨7579, 7707, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_419 :
    b6r1_00_evBoxOk 4 ⟨7707, 7835, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_420 :
    b6r1_00_evBoxOk 4 ⟨7835, 7963, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_421 :
    b6r1_00_evBoxOk 4 ⟨7963, 8091, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_422 :
    b6r1_00_evBoxOk 4 ⟨8091, 8219, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_423 :
    b6r1_00_evBoxOk 4 ⟨8219, 8347, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_424 :
    b6r1_00_evBoxOk 4 ⟨8347, 8475, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_425 :
    b6r1_00_evBoxOk 4 ⟨8475, 8603, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_426 :
    b6r1_00_evBoxOk 4 ⟨8603, 8731, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_427 :
    b6r1_00_evBoxOk 4 ⟨8731, 8859, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_428 :
    b6r1_00_evBoxOk 4 ⟨8859, 8987, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_429 :
    b6r1_00_evBoxOk 4 ⟨8987, 9115, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_430 :
    b6r1_00_evBoxOk 4 ⟨9115, 9371, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_431 :
    b6r1_00_evBoxOk 4 ⟨9371, 9627, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_432 :
    b6r1_00_evBoxOk 4 ⟨9627, 9883, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_433 :
    b6r1_00_evBoxOk 4 ⟨9883, 10139, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_434 :
    b6r1_00_evBoxOk 4 ⟨10139, 10395, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_435 :
    b6r1_00_evBoxOk 4 ⟨10395, 10651, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_436 :
    b6r1_00_evBoxOk 4 ⟨10651, 10907, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_437 :
    b6r1_00_evBoxOk 4 ⟨10907, 11163, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_438 :
    b6r1_00_evBoxOk 4 ⟨11163, 11419, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_439 :
    b6r1_00_evBoxOk 4 ⟨11419, 11675, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_440 :
    b6r1_00_evBoxOk 4 ⟨11675, 11931, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_441 :
    b6r1_00_evBoxOk 4 ⟨11931, 12187, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_442 :
    b6r1_00_evBoxOk 4 ⟨12187, 12443, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_443 :
    b6r1_00_evBoxOk 4 ⟨12443, 12699, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_444 :
    b6r1_00_evBoxOk 4 ⟨12699, 12955, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_445 :
    b6r1_00_evBoxOk 4 ⟨12955, 13211, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_446 :
    b6r1_00_evBoxOk 4 ⟨13211, 13723, 512, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_447 :
    b6r1_00_evBoxOk 4 ⟨13723, 14235, 512, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_448 :
    b6r1_00_evBoxOk 4 ⟨14235, 14747, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_449 :
    b6r1_00_evBoxOk 4 ⟨14747, 15259, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_450 :
    b6r1_00_evBoxOk 4 ⟨15259, 15771, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_451 :
    b6r1_00_evBoxOk 4 ⟨15771, 16283, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_452 :
    b6r1_00_evBoxOk 4 ⟨16283, 16795, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_453 :
    b6r1_00_evBoxOk 4 ⟨16795, 17307, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_454 :
    b6r1_00_evBoxOk 4 ⟨17307, 17819, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_455 :
    b6r1_00_evBoxOk 4 ⟨17819, 18331, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_456 :
    b6r1_00_evBoxOk 4 ⟨18331, 18843, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_457 :
    b6r1_00_evBoxOk 4 ⟨18843, 19355, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_458 :
    b6r1_00_evBoxOk 4 ⟨19355, 19867, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_459 :
    b6r1_00_evBoxOk 4 ⟨19867, 20379, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_460 :
    b6r1_00_evBoxOk 4 ⟨20379, 20891, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_461 :
    b6r1_00_evBoxOk 4 ⟨20891, 21403, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_462 :
    b6r1_00_evBoxOk 4 ⟨21403, 21915, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_463 :
    b6r1_00_evBoxOk 4 ⟨21915, 22939, 512, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_464 :
    b6r1_00_evBoxOk 4 ⟨45878, 47515, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_465 :
    b6r1_00_evBoxOk 4 ⟨47515, 49152, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      2799 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      5 1 (b6r1_00_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_59 <|
  hr
private theorem b6r1_00_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      3239 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      2799 512 (b6r1_00_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_119 <|
  hr
private theorem b6r1_00_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      3843 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      3239 512 (b6r1_00_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_179 <|
  hr
private theorem b6r1_00_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      4083 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      3843 512 (b6r1_00_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_239 <|
  hr
private theorem b6r1_00_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      4731 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      4083 512 (b6r1_00_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_299 <|
  hr
private theorem b6r1_00_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      5435 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      4731 512 (b6r1_00_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_359 <|
  hr
private theorem b6r1_00_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      7835 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      5435 512 (b6r1_00_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_419 <|
  hr
private theorem b6r1_00_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      7835 512 b6r1_00_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev4_465 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r1_00_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      4 48 1
      5 1 b6r1_00_ev4_boxes = true :=
  b6r1_00_ev4_ok_s0 <|
  b6r1_00_ev4_ok_s1 <|
  b6r1_00_ev4_ok_s2 <|
  b6r1_00_ev4_ok_s3 <|
  b6r1_00_ev4_ok_s4 <|
  b6r1_00_ev4_ok_s5 <|
  b6r1_00_ev4_ok_s6 <|
  b6r1_00_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
