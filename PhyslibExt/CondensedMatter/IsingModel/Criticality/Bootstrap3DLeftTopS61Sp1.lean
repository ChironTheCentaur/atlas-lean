/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS61Core

/-!
# Single Spin Chunk 1 for `[0.51530, 0.51560] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS61` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS61_sp4_0 :
    ltS61_boxOk 4 ⟨2560, 2561, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_1 :
    ltS61_boxOk 4 ⟨2561, 2563, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_2 :
    ltS61_boxOk 4 ⟨2563, 2565, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_3 :
    ltS61_boxOk 4 ⟨2565, 2567, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_4 :
    ltS61_boxOk 4 ⟨2567, 2569, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_5 :
    ltS61_boxOk 4 ⟨2569, 2571, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_6 :
    ltS61_boxOk 4 ⟨2571, 2573, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_7 :
    ltS61_boxOk 4 ⟨2573, 2575, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_8 :
    ltS61_boxOk 4 ⟨2575, 2577, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_9 :
    ltS61_boxOk 4 ⟨2577, 2579, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_10 :
    ltS61_boxOk 4 ⟨2579, 2581, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_11 :
    ltS61_boxOk 4 ⟨2581, 2583, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_12 :
    ltS61_boxOk 4 ⟨2583, 2587, 512, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_13 :
    ltS61_boxOk 4 ⟨2587, 2591, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_14 :
    ltS61_boxOk 4 ⟨2591, 2595, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_15 :
    ltS61_boxOk 4 ⟨2595, 2599, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_16 :
    ltS61_boxOk 4 ⟨2599, 2603, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_17 :
    ltS61_boxOk 4 ⟨2603, 2607, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_18 :
    ltS61_boxOk 4 ⟨2607, 2611, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_19 :
    ltS61_boxOk 4 ⟨2611, 2615, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_20 :
    ltS61_boxOk 4 ⟨2615, 2619, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_21 :
    ltS61_boxOk 4 ⟨2619, 2623, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_22 :
    ltS61_boxOk 4 ⟨2623, 2627, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_23 :
    ltS61_boxOk 4 ⟨2627, 2631, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_24 :
    ltS61_boxOk 4 ⟨2631, 2635, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_25 :
    ltS61_boxOk 4 ⟨2635, 2639, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_26 :
    ltS61_boxOk 4 ⟨2639, 2643, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_27 :
    ltS61_boxOk 4 ⟨2643, 2647, 512, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_28 :
    ltS61_boxOk 4 ⟨2647, 2649, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_29 :
    ltS61_boxOk 4 ⟨2649, 2651, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_30 :
    ltS61_boxOk 4 ⟨2651, 2653, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_31 :
    ltS61_boxOk 4 ⟨2653, 2655, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_32 :
    ltS61_boxOk 4 ⟨2655, 2657, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_33 :
    ltS61_boxOk 4 ⟨2657, 2659, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_34 :
    ltS61_boxOk 4 ⟨2659, 2661, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_35 :
    ltS61_boxOk 4 ⟨2661, 2663, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_36 :
    ltS61_boxOk 4 ⟨2663, 2665, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_37 :
    ltS61_boxOk 4 ⟨2665, 2667, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_38 :
    ltS61_boxOk 4 ⟨2667, 2669, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_39 :
    ltS61_boxOk 4 ⟨2669, 2671, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_40 :
    ltS61_boxOk 4 ⟨2671, 2673, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_41 :
    ltS61_boxOk 4 ⟨2673, 2675, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_42 :
    ltS61_boxOk 4 ⟨2675, 2677, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_43 :
    ltS61_boxOk 4 ⟨2677, 2679, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_44 :
    ltS61_boxOk 4 ⟨2679, 2681, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_45 :
    ltS61_boxOk 4 ⟨2681, 2683, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_46 :
    ltS61_boxOk 4 ⟨2683, 2685, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_47 :
    ltS61_boxOk 4 ⟨2685, 2687, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_48 :
    ltS61_boxOk 4 ⟨2687, 2689, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_49 :
    ltS61_boxOk 4 ⟨2689, 2691, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_50 :
    ltS61_boxOk 4 ⟨2691, 2693, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_51 :
    ltS61_boxOk 4 ⟨2693, 2695, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_52 :
    ltS61_boxOk 4 ⟨2695, 2697, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_53 :
    ltS61_boxOk 4 ⟨2697, 2699, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_54 :
    ltS61_boxOk 4 ⟨2699, 2701, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_55 :
    ltS61_boxOk 4 ⟨2701, 2703, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_56 :
    ltS61_boxOk 4 ⟨2703, 2705, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_57 :
    ltS61_boxOk 4 ⟨2705, 2707, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_58 :
    ltS61_boxOk 4 ⟨2707, 2709, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_59 :
    ltS61_boxOk 4 ⟨2709, 2711, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_60 :
    ltS61_boxOk 4 ⟨2711, 2713, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_61 :
    ltS61_boxOk 4 ⟨2713, 2715, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_62 :
    ltS61_boxOk 4 ⟨2715, 2717, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_63 :
    ltS61_boxOk 4 ⟨2717, 2719, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_64 :
    ltS61_boxOk 4 ⟨2719, 2721, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_65 :
    ltS61_boxOk 4 ⟨2721, 2723, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_66 :
    ltS61_boxOk 4 ⟨2723, 2725, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_67 :
    ltS61_boxOk 4 ⟨2725, 2727, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_68 :
    ltS61_boxOk 4 ⟨2727, 2729, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_69 :
    ltS61_boxOk 4 ⟨2729, 2731, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_70 :
    ltS61_boxOk 4 ⟨2731, 2733, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_71 :
    ltS61_boxOk 4 ⟨2733, 2735, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_72 :
    ltS61_boxOk 4 ⟨2735, 2737, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_73 :
    ltS61_boxOk 4 ⟨2737, 2739, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_74 :
    ltS61_boxOk 4 ⟨2739, 2741, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_75 :
    ltS61_boxOk 4 ⟨2741, 2743, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_76 :
    ltS61_boxOk 4 ⟨2743, 2745, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_77 :
    ltS61_boxOk 4 ⟨2745, 2747, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_78 :
    ltS61_boxOk 4 ⟨2747, 2749, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_79 :
    ltS61_boxOk 4 ⟨2749, 2751, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_80 :
    ltS61_boxOk 4 ⟨2751, 2753, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_81 :
    ltS61_boxOk 4 ⟨2753, 2755, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_82 :
    ltS61_boxOk 4 ⟨2755, 2757, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_83 :
    ltS61_boxOk 4 ⟨2757, 2759, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_84 :
    ltS61_boxOk 4 ⟨2759, 2761, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_85 :
    ltS61_boxOk 4 ⟨2761, 2763, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_86 :
    ltS61_boxOk 4 ⟨2763, 2765, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_87 :
    ltS61_boxOk 4 ⟨2765, 2767, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_88 :
    ltS61_boxOk 4 ⟨2767, 2771, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_89 :
    ltS61_boxOk 4 ⟨2771, 2775, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_90 :
    ltS61_boxOk 4 ⟨2775, 2779, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_91 :
    ltS61_boxOk 4 ⟨2779, 2783, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_92 :
    ltS61_boxOk 4 ⟨2783, 2787, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_93 :
    ltS61_boxOk 4 ⟨2787, 2791, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_94 :
    ltS61_boxOk 4 ⟨2791, 2795, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_95 :
    ltS61_boxOk 4 ⟨2795, 2799, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_96 :
    ltS61_boxOk 4 ⟨2799, 2803, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_97 :
    ltS61_boxOk 4 ⟨2803, 2807, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_98 :
    ltS61_boxOk 4 ⟨2807, 2811, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_99 :
    ltS61_boxOk 4 ⟨2811, 2815, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_100 :
    ltS61_boxOk 4 ⟨2815, 2819, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_101 :
    ltS61_boxOk 4 ⟨2819, 2823, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_102 :
    ltS61_boxOk 4 ⟨2823, 2827, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_103 :
    ltS61_boxOk 4 ⟨2827, 2831, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_104 :
    ltS61_boxOk 4 ⟨2831, 2835, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_105 :
    ltS61_boxOk 4 ⟨2835, 2839, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_106 :
    ltS61_boxOk 4 ⟨2839, 2843, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_107 :
    ltS61_boxOk 4 ⟨2843, 2847, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_108 :
    ltS61_boxOk 4 ⟨2847, 2851, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_109 :
    ltS61_boxOk 4 ⟨2851, 2855, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_110 :
    ltS61_boxOk 4 ⟨2855, 2859, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_111 :
    ltS61_boxOk 4 ⟨2859, 2863, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_112 :
    ltS61_boxOk 4 ⟨2863, 2867, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_113 :
    ltS61_boxOk 4 ⟨2867, 2871, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_114 :
    ltS61_boxOk 4 ⟨2871, 2875, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_115 :
    ltS61_boxOk 4 ⟨2875, 2879, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_116 :
    ltS61_boxOk 4 ⟨2879, 2883, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_117 :
    ltS61_boxOk 4 ⟨2883, 2887, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_118 :
    ltS61_boxOk 4 ⟨2887, 2891, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_119 :
    ltS61_boxOk 4 ⟨2891, 2895, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_120 :
    ltS61_boxOk 4 ⟨2895, 2899, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_121 :
    ltS61_boxOk 4 ⟨2899, 2903, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_122 :
    ltS61_boxOk 4 ⟨2903, 2907, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_123 :
    ltS61_boxOk 4 ⟨2907, 2915, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_124 :
    ltS61_boxOk 4 ⟨2915, 2923, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_125 :
    ltS61_boxOk 4 ⟨2923, 2931, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_126 :
    ltS61_boxOk 4 ⟨2931, 2939, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_127 :
    ltS61_boxOk 4 ⟨2939, 2947, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_128 :
    ltS61_boxOk 4 ⟨2947, 2955, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_129 :
    ltS61_boxOk 4 ⟨2955, 2963, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_130 :
    ltS61_boxOk 4 ⟨2963, 2971, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_131 :
    ltS61_boxOk 4 ⟨2971, 2979, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_132 :
    ltS61_boxOk 4 ⟨2979, 2987, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_133 :
    ltS61_boxOk 4 ⟨2987, 2995, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_134 :
    ltS61_boxOk 4 ⟨2995, 3003, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_135 :
    ltS61_boxOk 4 ⟨3003, 3011, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_136 :
    ltS61_boxOk 4 ⟨3011, 3019, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_137 :
    ltS61_boxOk 4 ⟨3019, 3027, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_138 :
    ltS61_boxOk 4 ⟨3027, 3035, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_139 :
    ltS61_boxOk 4 ⟨3035, 3043, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_140 :
    ltS61_boxOk 4 ⟨3043, 3051, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_141 :
    ltS61_boxOk 4 ⟨3051, 3059, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_142 :
    ltS61_boxOk 4 ⟨3059, 3067, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_143 :
    ltS61_boxOk 4 ⟨3067, 3075, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_144 :
    ltS61_boxOk 4 ⟨3075, 3083, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_145 :
    ltS61_boxOk 4 ⟨3083, 3091, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_146 :
    ltS61_boxOk 4 ⟨3091, 3099, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_147 :
    ltS61_boxOk 4 ⟨3099, 3107, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_148 :
    ltS61_boxOk 4 ⟨3107, 3115, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_149 :
    ltS61_boxOk 4 ⟨3115, 3123, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_150 :
    ltS61_boxOk 4 ⟨3123, 3131, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_151 :
    ltS61_boxOk 4 ⟨3131, 3139, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_152 :
    ltS61_boxOk 4 ⟨3139, 3147, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_153 :
    ltS61_boxOk 4 ⟨3147, 3155, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_154 :
    ltS61_boxOk 4 ⟨3155, 3163, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_155 :
    ltS61_boxOk 4 ⟨3163, 3171, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_156 :
    ltS61_boxOk 4 ⟨3171, 3179, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_157 :
    ltS61_boxOk 4 ⟨3179, 3187, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_158 :
    ltS61_boxOk 4 ⟨3187, 3195, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_159 :
    ltS61_boxOk 4 ⟨3195, 3203, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_160 :
    ltS61_boxOk 4 ⟨3203, 3211, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_161 :
    ltS61_boxOk 4 ⟨3211, 3219, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_162 :
    ltS61_boxOk 4 ⟨3219, 3227, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_163 :
    ltS61_boxOk 4 ⟨3227, 3235, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_164 :
    ltS61_boxOk 4 ⟨3235, 3243, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_165 :
    ltS61_boxOk 4 ⟨3243, 3251, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_166 :
    ltS61_boxOk 4 ⟨3251, 3259, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_167 :
    ltS61_boxOk 4 ⟨3259, 3267, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_168 :
    ltS61_boxOk 4 ⟨3267, 3275, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_169 :
    ltS61_boxOk 4 ⟨3275, 3283, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_170 :
    ltS61_boxOk 4 ⟨3283, 3291, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_171 :
    ltS61_boxOk 4 ⟨3291, 3299, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_172 :
    ltS61_boxOk 4 ⟨3299, 3307, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_173 :
    ltS61_boxOk 4 ⟨3307, 3315, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_174 :
    ltS61_boxOk 4 ⟨3315, 3323, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_175 :
    ltS61_boxOk 4 ⟨3323, 3331, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_176 :
    ltS61_boxOk 4 ⟨3331, 3339, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_177 :
    ltS61_boxOk 4 ⟨3339, 3347, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_178 :
    ltS61_boxOk 4 ⟨3347, 3355, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_179 :
    ltS61_boxOk 4 ⟨3355, 3363, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_180 :
    ltS61_boxOk 4 ⟨3363, 3371, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_181 :
    ltS61_boxOk 4 ⟨3371, 3379, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_182 :
    ltS61_boxOk 4 ⟨3379, 3387, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_183 :
    ltS61_boxOk 4 ⟨3387, 3395, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_184 :
    ltS61_boxOk 4 ⟨3395, 3403, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_185 :
    ltS61_boxOk 4 ⟨3403, 3411, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_186 :
    ltS61_boxOk 4 ⟨3411, 3419, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_187 :
    ltS61_boxOk 4 ⟨3419, 3427, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_188 :
    ltS61_boxOk 4 ⟨3427, 3435, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_189 :
    ltS61_boxOk 4 ⟨3435, 3443, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_190 :
    ltS61_boxOk 4 ⟨3443, 3451, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_191 :
    ltS61_boxOk 4 ⟨3451, 3459, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_192 :
    ltS61_boxOk 4 ⟨3459, 3467, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_193 :
    ltS61_boxOk 4 ⟨3467, 3475, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_194 :
    ltS61_boxOk 4 ⟨3475, 3483, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_195 :
    ltS61_boxOk 4 ⟨3483, 3491, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_196 :
    ltS61_boxOk 4 ⟨3491, 3499, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_197 :
    ltS61_boxOk 4 ⟨3499, 3507, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_198 :
    ltS61_boxOk 4 ⟨3507, 3515, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_199 :
    ltS61_boxOk 4 ⟨3515, 3523, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_200 :
    ltS61_boxOk 4 ⟨3523, 3531, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_201 :
    ltS61_boxOk 4 ⟨3531, 3539, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_202 :
    ltS61_boxOk 4 ⟨3539, 3547, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_203 :
    ltS61_boxOk 4 ⟨3547, 3555, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_204 :
    ltS61_boxOk 4 ⟨3555, 3563, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_205 :
    ltS61_boxOk 4 ⟨3563, 3571, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_206 :
    ltS61_boxOk 4 ⟨3571, 3579, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_207 :
    ltS61_boxOk 4 ⟨3579, 3587, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_208 :
    ltS61_boxOk 4 ⟨3587, 3595, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_209 :
    ltS61_boxOk 4 ⟨3595, 3603, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_210 :
    ltS61_boxOk 4 ⟨3603, 3611, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_211 :
    ltS61_boxOk 4 ⟨3611, 3619, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_212 :
    ltS61_boxOk 4 ⟨3619, 3627, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_213 :
    ltS61_boxOk 4 ⟨3627, 3635, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_214 :
    ltS61_boxOk 4 ⟨3635, 3643, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_215 :
    ltS61_boxOk 4 ⟨3643, 3651, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_216 :
    ltS61_boxOk 4 ⟨3651, 3659, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_217 :
    ltS61_boxOk 4 ⟨3659, 3667, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_218 :
    ltS61_boxOk 4 ⟨3667, 3675, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_219 :
    ltS61_boxOk 4 ⟨3675, 3683, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_220 :
    ltS61_boxOk 4 ⟨3683, 3691, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_221 :
    ltS61_boxOk 4 ⟨3691, 3699, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_222 :
    ltS61_boxOk 4 ⟨3699, 3707, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_223 :
    ltS61_boxOk 4 ⟨3707, 3715, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_224 :
    ltS61_boxOk 4 ⟨3715, 3723, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_225 :
    ltS61_boxOk 4 ⟨3723, 3731, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_226 :
    ltS61_boxOk 4 ⟨3731, 3739, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_227 :
    ltS61_boxOk 4 ⟨3739, 3747, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_228 :
    ltS61_boxOk 4 ⟨3747, 3755, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_229 :
    ltS61_boxOk 4 ⟨3755, 3763, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_230 :
    ltS61_boxOk 4 ⟨3763, 3771, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_231 :
    ltS61_boxOk 4 ⟨3771, 3779, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_232 :
    ltS61_boxOk 4 ⟨3779, 3787, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_233 :
    ltS61_boxOk 4 ⟨3787, 3795, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_234 :
    ltS61_boxOk 4 ⟨3795, 3803, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_235 :
    ltS61_boxOk 4 ⟨3803, 3811, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_236 :
    ltS61_boxOk 4 ⟨3811, 3819, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_237 :
    ltS61_boxOk 4 ⟨3819, 3827, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_238 :
    ltS61_boxOk 4 ⟨3827, 3835, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_239 :
    ltS61_boxOk 4 ⟨3835, 3843, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_240 :
    ltS61_boxOk 4 ⟨3843, 3847, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_241 :
    ltS61_boxOk 4 ⟨3847, 3851, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_242 :
    ltS61_boxOk 4 ⟨3851, 3855, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_243 :
    ltS61_boxOk 4 ⟨3855, 3859, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_244 :
    ltS61_boxOk 4 ⟨3859, 3863, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_245 :
    ltS61_boxOk 4 ⟨3863, 3867, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_246 :
    ltS61_boxOk 4 ⟨3867, 3871, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_247 :
    ltS61_boxOk 4 ⟨3871, 3875, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_248 :
    ltS61_boxOk 4 ⟨3875, 3879, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_249 :
    ltS61_boxOk 4 ⟨3879, 3883, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_250 :
    ltS61_boxOk 4 ⟨3883, 3887, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_251 :
    ltS61_boxOk 4 ⟨3887, 3891, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_252 :
    ltS61_boxOk 4 ⟨3891, 3895, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_253 :
    ltS61_boxOk 4 ⟨3895, 3899, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_254 :
    ltS61_boxOk 4 ⟨3899, 3903, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_255 :
    ltS61_boxOk 4 ⟨3903, 3907, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_256 :
    ltS61_boxOk 4 ⟨3907, 3911, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_257 :
    ltS61_boxOk 4 ⟨3911, 3915, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_258 :
    ltS61_boxOk 4 ⟨3915, 3919, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_259 :
    ltS61_boxOk 4 ⟨3919, 3923, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_260 :
    ltS61_boxOk 4 ⟨3923, 3927, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_261 :
    ltS61_boxOk 4 ⟨3927, 3931, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_262 :
    ltS61_boxOk 4 ⟨3931, 3935, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_263 :
    ltS61_boxOk 4 ⟨3935, 3939, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_264 :
    ltS61_boxOk 4 ⟨3939, 3943, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_265 :
    ltS61_boxOk 4 ⟨3943, 3951, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_266 :
    ltS61_boxOk 4 ⟨3951, 3959, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_267 :
    ltS61_boxOk 4 ⟨3959, 3967, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_268 :
    ltS61_boxOk 4 ⟨3967, 3975, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_269 :
    ltS61_boxOk 4 ⟨3975, 3983, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_270 :
    ltS61_boxOk 4 ⟨3983, 3991, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_271 :
    ltS61_boxOk 4 ⟨3991, 3999, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_272 :
    ltS61_boxOk 4 ⟨3999, 4007, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_273 :
    ltS61_boxOk 4 ⟨4007, 4015, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_274 :
    ltS61_boxOk 4 ⟨4015, 4023, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_275 :
    ltS61_boxOk 4 ⟨4023, 4031, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_276 :
    ltS61_boxOk 4 ⟨4031, 4039, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_277 :
    ltS61_boxOk 4 ⟨4039, 4047, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_278 :
    ltS61_boxOk 4 ⟨4047, 4055, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_279 :
    ltS61_boxOk 4 ⟨4055, 4063, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_280 :
    ltS61_boxOk 4 ⟨4063, 4071, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_281 :
    ltS61_boxOk 4 ⟨4071, 4079, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_282 :
    ltS61_boxOk 4 ⟨4079, 4087, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_283 :
    ltS61_boxOk 4 ⟨4087, 4095, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_284 :
    ltS61_boxOk 4 ⟨4095, 4103, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_285 :
    ltS61_boxOk 4 ⟨4103, 4111, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_286 :
    ltS61_boxOk 4 ⟨4111, 4119, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_287 :
    ltS61_boxOk 4 ⟨4119, 4127, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_288 :
    ltS61_boxOk 4 ⟨4127, 4135, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_289 :
    ltS61_boxOk 4 ⟨4135, 4143, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_290 :
    ltS61_boxOk 4 ⟨4143, 4151, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_291 :
    ltS61_boxOk 4 ⟨4151, 4159, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_292 :
    ltS61_boxOk 4 ⟨4159, 4167, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_293 :
    ltS61_boxOk 4 ⟨4167, 4175, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_294 :
    ltS61_boxOk 4 ⟨4175, 4183, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_295 :
    ltS61_boxOk 4 ⟨4183, 4191, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_296 :
    ltS61_boxOk 4 ⟨4191, 4199, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_297 :
    ltS61_boxOk 4 ⟨4199, 4207, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_298 :
    ltS61_boxOk 4 ⟨4207, 4223, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_299 :
    ltS61_boxOk 4 ⟨4223, 4239, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_300 :
    ltS61_boxOk 4 ⟨4239, 4255, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_301 :
    ltS61_boxOk 4 ⟨4255, 4271, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_302 :
    ltS61_boxOk 4 ⟨4271, 4287, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_303 :
    ltS61_boxOk 4 ⟨4287, 4303, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_304 :
    ltS61_boxOk 4 ⟨4303, 4319, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_305 :
    ltS61_boxOk 4 ⟨4319, 4335, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_306 :
    ltS61_boxOk 4 ⟨4335, 4351, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_307 :
    ltS61_boxOk 4 ⟨4351, 4367, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_308 :
    ltS61_boxOk 4 ⟨4367, 4383, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_309 :
    ltS61_boxOk 4 ⟨4383, 4399, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_310 :
    ltS61_boxOk 4 ⟨4399, 4415, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_311 :
    ltS61_boxOk 4 ⟨4415, 4431, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_312 :
    ltS61_boxOk 4 ⟨4431, 4447, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_313 :
    ltS61_boxOk 4 ⟨4447, 4463, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_314 :
    ltS61_boxOk 4 ⟨4463, 4479, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_315 :
    ltS61_boxOk 4 ⟨4479, 4495, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_316 :
    ltS61_boxOk 4 ⟨4495, 4511, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_317 :
    ltS61_boxOk 4 ⟨4511, 4527, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_318 :
    ltS61_boxOk 4 ⟨4527, 4543, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_319 :
    ltS61_boxOk 4 ⟨4543, 4559, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_320 :
    ltS61_boxOk 4 ⟨4559, 4575, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_321 :
    ltS61_boxOk 4 ⟨4575, 4591, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_322 :
    ltS61_boxOk 4 ⟨4591, 4607, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_323 :
    ltS61_boxOk 4 ⟨4607, 4639, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_324 :
    ltS61_boxOk 4 ⟨4639, 4671, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_325 :
    ltS61_boxOk 4 ⟨4671, 4703, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_326 :
    ltS61_boxOk 4 ⟨4703, 4735, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_327 :
    ltS61_boxOk 4 ⟨4735, 4767, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_328 :
    ltS61_boxOk 4 ⟨4767, 4799, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_329 :
    ltS61_boxOk 4 ⟨4799, 4831, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_330 :
    ltS61_boxOk 4 ⟨4831, 4863, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_331 :
    ltS61_boxOk 4 ⟨4863, 4895, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_332 :
    ltS61_boxOk 4 ⟨4895, 4927, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_333 :
    ltS61_boxOk 4 ⟨4927, 4959, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_334 :
    ltS61_boxOk 4 ⟨4959, 4991, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_335 :
    ltS61_boxOk 4 ⟨4991, 5023, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_336 :
    ltS61_boxOk 4 ⟨5023, 5055, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_337 :
    ltS61_boxOk 4 ⟨5055, 5087, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_338 :
    ltS61_boxOk 4 ⟨5087, 5119, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_339 :
    ltS61_boxOk 4 ⟨5119, 5151, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_340 :
    ltS61_boxOk 4 ⟨5151, 5183, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_341 :
    ltS61_boxOk 4 ⟨5183, 5215, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_342 :
    ltS61_boxOk 4 ⟨5215, 5247, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_343 :
    ltS61_boxOk 4 ⟨5247, 5279, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_344 :
    ltS61_boxOk 4 ⟨5279, 5311, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_345 :
    ltS61_boxOk 4 ⟨5311, 5375, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_346 :
    ltS61_boxOk 4 ⟨5375, 5439, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_347 :
    ltS61_boxOk 4 ⟨5439, 5503, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_348 :
    ltS61_boxOk 4 ⟨5503, 5567, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_349 :
    ltS61_boxOk 4 ⟨5567, 5631, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_350 :
    ltS61_boxOk 4 ⟨5631, 5695, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_351 :
    ltS61_boxOk 4 ⟨5695, 5759, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_352 :
    ltS61_boxOk 4 ⟨5759, 5823, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_353 :
    ltS61_boxOk 4 ⟨5823, 5887, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_354 :
    ltS61_boxOk 4 ⟨5887, 5951, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_355 :
    ltS61_boxOk 4 ⟨5951, 6015, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_356 :
    ltS61_boxOk 4 ⟨6015, 6079, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_357 :
    ltS61_boxOk 4 ⟨6079, 6143, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_358 :
    ltS61_boxOk 4 ⟨6143, 6207, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_359 :
    ltS61_boxOk 4 ⟨6207, 6271, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_360 :
    ltS61_boxOk 4 ⟨6271, 6335, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_361 :
    ltS61_boxOk 4 ⟨6335, 6399, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_362 :
    ltS61_boxOk 4 ⟨6399, 6463, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_363 :
    ltS61_boxOk 4 ⟨6463, 6527, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_364 :
    ltS61_boxOk 4 ⟨6527, 6655, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_365 :
    ltS61_boxOk 4 ⟨6655, 6783, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_366 :
    ltS61_boxOk 4 ⟨6783, 6911, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_367 :
    ltS61_boxOk 4 ⟨6911, 7039, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_368 :
    ltS61_boxOk 4 ⟨7039, 7167, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_369 :
    ltS61_boxOk 4 ⟨7167, 7295, 512, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_370 :
    ltS61_boxOk 4 ⟨7295, 7423, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_371 :
    ltS61_boxOk 4 ⟨7423, 7551, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_372 :
    ltS61_boxOk 4 ⟨7551, 7679, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_373 :
    ltS61_boxOk 4 ⟨7679, 7807, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_374 :
    ltS61_boxOk 4 ⟨7807, 7935, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_375 :
    ltS61_boxOk 4 ⟨7935, 8063, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_376 :
    ltS61_boxOk 4 ⟨8063, 8191, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_377 :
    ltS61_boxOk 4 ⟨8191, 8319, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_378 :
    ltS61_boxOk 4 ⟨8319, 8447, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_379 :
    ltS61_boxOk 4 ⟨8447, 8575, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_380 :
    ltS61_boxOk 4 ⟨8575, 8703, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_381 :
    ltS61_boxOk 4 ⟨8703, 8959, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_382 :
    ltS61_boxOk 4 ⟨8959, 9215, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_383 :
    ltS61_boxOk 4 ⟨9215, 9471, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_384 :
    ltS61_boxOk 4 ⟨9471, 9727, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_385 :
    ltS61_boxOk 4 ⟨9727, 9983, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_386 :
    ltS61_boxOk 4 ⟨9983, 10239, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_387 :
    ltS61_boxOk 4 ⟨10239, 10495, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_388 :
    ltS61_boxOk 4 ⟨10495, 10751, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_389 :
    ltS61_boxOk 4 ⟨10751, 11007, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_390 :
    ltS61_boxOk 4 ⟨11007, 11263, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_391 :
    ltS61_boxOk 4 ⟨11263, 11519, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_392 :
    ltS61_boxOk 4 ⟨11519, 11775, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_393 :
    ltS61_boxOk 4 ⟨11775, 12031, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_394 :
    ltS61_boxOk 4 ⟨12031, 12287, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_395 :
    ltS61_boxOk 4 ⟨12287, 12543, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_396 :
    ltS61_boxOk 4 ⟨12543, 13055, 512, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_397 :
    ltS61_boxOk 4 ⟨13055, 13567, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_398 :
    ltS61_boxOk 4 ⟨13567, 14079, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_399 :
    ltS61_boxOk 4 ⟨14079, 14591, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_400 :
    ltS61_boxOk 4 ⟨14591, 15103, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_401 :
    ltS61_boxOk 4 ⟨15103, 15615, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_402 :
    ltS61_boxOk 4 ⟨15615, 16127, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_403 :
    ltS61_boxOk 4 ⟨16127, 16639, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_404 :
    ltS61_boxOk 4 ⟨16639, 17151, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_405 :
    ltS61_boxOk 4 ⟨17151, 17663, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_406 :
    ltS61_boxOk 4 ⟨17663, 18175, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_407 :
    ltS61_boxOk 4 ⟨18175, 18687, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_408 :
    ltS61_boxOk 4 ⟨18687, 19199, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_409 :
    ltS61_boxOk 4 ⟨19199, 19711, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_410 :
    ltS61_boxOk 4 ⟨19711, 20735, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_411 :
    ltS61_boxOk 4 ⟨20735, 21759, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_412 :
    ltS61_boxOk 4 ⟨21759, 22783, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_413 :
    ltS61_boxOk 4 ⟨22783, 23807, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_414 :
    ltS61_boxOk 4 ⟨23807, 24831, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_415 :
    ltS61_boxOk 4 ⟨24831, 25855, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_416 :
    ltS61_boxOk 4 ⟨25855, 26879, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_417 :
    ltS61_boxOk 4 ⟨26879, 27903, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_418 :
    ltS61_boxOk 4 ⟨27903, 28927, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_419 :
    ltS61_boxOk 4 ⟨57854, 59647, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_420 :
    ltS61_boxOk 4 ⟨59647, 61440, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp4_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      2711 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      5 1 (ltS61_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_59 <|
  hr
private theorem ltS61_sp4_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      2895 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      2711 512 (ltS61_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_119 <|
  hr
private theorem ltS61_sp4_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      3363 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      2895 512 (ltS61_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_179 <|
  hr
private theorem ltS61_sp4_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      3843 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      3363 512 (ltS61_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_239 <|
  hr
private theorem ltS61_sp4_ok_s4 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      4239 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      3843 512 (ltS61_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_299 <|
  hr
private theorem ltS61_sp4_ok_s5 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      6271 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      4239 512 (ltS61_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_359 <|
  hr
private theorem ltS61_sp4_ok_s6 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      59647 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      6271 512 (ltS61_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_419 <|
  hr
private theorem ltS61_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      59647 1024 ltS61_sp4_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp4_420 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS61_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      4 60 1
      5 1 ltS61_sp4_boxes = true :=
  ltS61_sp4_ok_s0 <|
  ltS61_sp4_ok_s1 <|
  ltS61_sp4_ok_s2 <|
  ltS61_sp4_ok_s3 <|
  ltS61_sp4_ok_s4 <|
  ltS61_sp4_ok_s5 <|
  ltS61_sp4_ok_s6 <|
  ltS61_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
