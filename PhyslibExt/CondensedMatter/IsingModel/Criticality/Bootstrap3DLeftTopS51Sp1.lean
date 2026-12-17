/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS51Core

/-!
# Single Spin Chunk 1 for `[0.5125, 0.5130] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS51` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS51_sp4_0 :
    ltS51_boxOk 4 ⟨2560, 2561, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_1 :
    ltS51_boxOk 4 ⟨2561, 2562, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_2 :
    ltS51_boxOk 4 ⟨2562, 2563, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_3 :
    ltS51_boxOk 4 ⟨2563, 2564, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_4 :
    ltS51_boxOk 4 ⟨2564, 2565, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_5 :
    ltS51_boxOk 4 ⟨2565, 2567, 512, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_6 :
    ltS51_boxOk 4 ⟨2567, 2569, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_7 :
    ltS51_boxOk 4 ⟨2569, 2571, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_8 :
    ltS51_boxOk 4 ⟨2571, 2573, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_9 :
    ltS51_boxOk 4 ⟨2573, 2575, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_10 :
    ltS51_boxOk 4 ⟨2575, 2577, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_11 :
    ltS51_boxOk 4 ⟨2577, 2579, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_12 :
    ltS51_boxOk 4 ⟨2579, 2581, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_13 :
    ltS51_boxOk 4 ⟨2581, 2583, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_14 :
    ltS51_boxOk 4 ⟨2583, 2585, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_15 :
    ltS51_boxOk 4 ⟨2585, 2587, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_16 :
    ltS51_boxOk 4 ⟨2587, 2589, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_17 :
    ltS51_boxOk 4 ⟨2589, 2591, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_18 :
    ltS51_boxOk 4 ⟨2591, 2593, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_19 :
    ltS51_boxOk 4 ⟨2593, 2595, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_20 :
    ltS51_boxOk 4 ⟨2595, 2597, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_21 :
    ltS51_boxOk 4 ⟨2597, 2599, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_22 :
    ltS51_boxOk 4 ⟨2599, 2601, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_23 :
    ltS51_boxOk 4 ⟨2601, 2603, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_24 :
    ltS51_boxOk 4 ⟨2603, 2605, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_25 :
    ltS51_boxOk 4 ⟨2605, 2607, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_26 :
    ltS51_boxOk 4 ⟨2607, 2609, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_27 :
    ltS51_boxOk 4 ⟨2609, 2611, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_28 :
    ltS51_boxOk 4 ⟨2611, 2613, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_29 :
    ltS51_boxOk 4 ⟨2613, 2615, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_30 :
    ltS51_boxOk 4 ⟨2615, 2617, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_31 :
    ltS51_boxOk 4 ⟨2617, 2619, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_32 :
    ltS51_boxOk 4 ⟨2619, 2621, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_33 :
    ltS51_boxOk 4 ⟨2621, 2623, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_34 :
    ltS51_boxOk 4 ⟨2623, 2625, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_35 :
    ltS51_boxOk 4 ⟨2625, 2627, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_36 :
    ltS51_boxOk 4 ⟨2627, 2629, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_37 :
    ltS51_boxOk 4 ⟨2629, 2631, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_38 :
    ltS51_boxOk 4 ⟨2631, 2633, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_39 :
    ltS51_boxOk 4 ⟨2633, 2635, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_40 :
    ltS51_boxOk 4 ⟨2635, 2637, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_41 :
    ltS51_boxOk 4 ⟨2637, 2639, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_42 :
    ltS51_boxOk 4 ⟨2639, 2641, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_43 :
    ltS51_boxOk 4 ⟨2641, 2643, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_44 :
    ltS51_boxOk 4 ⟨2643, 2645, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_45 :
    ltS51_boxOk 4 ⟨2645, 2647, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_46 :
    ltS51_boxOk 4 ⟨2647, 2649, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_47 :
    ltS51_boxOk 4 ⟨2649, 2651, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_48 :
    ltS51_boxOk 4 ⟨2651, 2653, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_49 :
    ltS51_boxOk 4 ⟨2653, 2655, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_50 :
    ltS51_boxOk 4 ⟨2655, 2657, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_51 :
    ltS51_boxOk 4 ⟨2657, 2659, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_52 :
    ltS51_boxOk 4 ⟨2659, 2661, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_53 :
    ltS51_boxOk 4 ⟨2661, 2663, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_54 :
    ltS51_boxOk 4 ⟨2663, 2665, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_55 :
    ltS51_boxOk 4 ⟨2665, 2667, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_56 :
    ltS51_boxOk 4 ⟨2667, 2669, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_57 :
    ltS51_boxOk 4 ⟨2669, 2671, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_58 :
    ltS51_boxOk 4 ⟨2671, 2673, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_59 :
    ltS51_boxOk 4 ⟨2673, 2675, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_60 :
    ltS51_boxOk 4 ⟨2675, 2677, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_61 :
    ltS51_boxOk 4 ⟨2677, 2679, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_62 :
    ltS51_boxOk 4 ⟨2679, 2683, 512, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_63 :
    ltS51_boxOk 4 ⟨2683, 2687, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_64 :
    ltS51_boxOk 4 ⟨2687, 2691, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_65 :
    ltS51_boxOk 4 ⟨2691, 2695, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_66 :
    ltS51_boxOk 4 ⟨2695, 2699, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_67 :
    ltS51_boxOk 4 ⟨2699, 2703, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_68 :
    ltS51_boxOk 4 ⟨2703, 2707, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_69 :
    ltS51_boxOk 4 ⟨2707, 2711, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_70 :
    ltS51_boxOk 4 ⟨2711, 2715, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_71 :
    ltS51_boxOk 4 ⟨2715, 2719, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_72 :
    ltS51_boxOk 4 ⟨2719, 2723, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_73 :
    ltS51_boxOk 4 ⟨2723, 2727, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_74 :
    ltS51_boxOk 4 ⟨2727, 2731, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_75 :
    ltS51_boxOk 4 ⟨2731, 2735, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_76 :
    ltS51_boxOk 4 ⟨2735, 2739, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_77 :
    ltS51_boxOk 4 ⟨2739, 2743, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_78 :
    ltS51_boxOk 4 ⟨2743, 2747, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_79 :
    ltS51_boxOk 4 ⟨2747, 2751, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_80 :
    ltS51_boxOk 4 ⟨2751, 2755, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_81 :
    ltS51_boxOk 4 ⟨2755, 2759, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_82 :
    ltS51_boxOk 4 ⟨2759, 2763, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_83 :
    ltS51_boxOk 4 ⟨2763, 2767, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_84 :
    ltS51_boxOk 4 ⟨2767, 2771, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_85 :
    ltS51_boxOk 4 ⟨2771, 2775, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_86 :
    ltS51_boxOk 4 ⟨2775, 2779, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_87 :
    ltS51_boxOk 4 ⟨2779, 2783, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_88 :
    ltS51_boxOk 4 ⟨2783, 2787, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_89 :
    ltS51_boxOk 4 ⟨2787, 2791, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_90 :
    ltS51_boxOk 4 ⟨2791, 2795, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_91 :
    ltS51_boxOk 4 ⟨2795, 2799, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_92 :
    ltS51_boxOk 4 ⟨2799, 2803, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_93 :
    ltS51_boxOk 4 ⟨2803, 2807, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_94 :
    ltS51_boxOk 4 ⟨2807, 2811, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_95 :
    ltS51_boxOk 4 ⟨2811, 2815, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_96 :
    ltS51_boxOk 4 ⟨2815, 2819, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_97 :
    ltS51_boxOk 4 ⟨2819, 2823, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_98 :
    ltS51_boxOk 4 ⟨2823, 2827, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_99 :
    ltS51_boxOk 4 ⟨2827, 2831, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_100 :
    ltS51_boxOk 4 ⟨2831, 2835, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_101 :
    ltS51_boxOk 4 ⟨2835, 2839, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_102 :
    ltS51_boxOk 4 ⟨2839, 2843, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_103 :
    ltS51_boxOk 4 ⟨2843, 2847, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_104 :
    ltS51_boxOk 4 ⟨2847, 2851, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_105 :
    ltS51_boxOk 4 ⟨2851, 2855, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_106 :
    ltS51_boxOk 4 ⟨2855, 2859, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_107 :
    ltS51_boxOk 4 ⟨2859, 2863, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_108 :
    ltS51_boxOk 4 ⟨2863, 2867, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_109 :
    ltS51_boxOk 4 ⟨2867, 2871, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_110 :
    ltS51_boxOk 4 ⟨2871, 2875, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_111 :
    ltS51_boxOk 4 ⟨2875, 2879, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_112 :
    ltS51_boxOk 4 ⟨2879, 2883, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_113 :
    ltS51_boxOk 4 ⟨2883, 2887, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_114 :
    ltS51_boxOk 4 ⟨2887, 2891, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_115 :
    ltS51_boxOk 4 ⟨2891, 2895, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_116 :
    ltS51_boxOk 4 ⟨2895, 2899, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_117 :
    ltS51_boxOk 4 ⟨2899, 2903, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_118 :
    ltS51_boxOk 4 ⟨2903, 2907, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_119 :
    ltS51_boxOk 4 ⟨2907, 2911, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_120 :
    ltS51_boxOk 4 ⟨2911, 2915, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_121 :
    ltS51_boxOk 4 ⟨2915, 2919, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_122 :
    ltS51_boxOk 4 ⟨2919, 2923, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_123 :
    ltS51_boxOk 4 ⟨2923, 2927, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_124 :
    ltS51_boxOk 4 ⟨2927, 2931, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_125 :
    ltS51_boxOk 4 ⟨2931, 2935, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_126 :
    ltS51_boxOk 4 ⟨2935, 2939, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_127 :
    ltS51_boxOk 4 ⟨2939, 2943, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_128 :
    ltS51_boxOk 4 ⟨2943, 2947, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_129 :
    ltS51_boxOk 4 ⟨2947, 2951, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_130 :
    ltS51_boxOk 4 ⟨2951, 2955, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_131 :
    ltS51_boxOk 4 ⟨2955, 2959, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_132 :
    ltS51_boxOk 4 ⟨2959, 2967, 512, 28, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_133 :
    ltS51_boxOk 4 ⟨2967, 2975, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_134 :
    ltS51_boxOk 4 ⟨2975, 2983, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_135 :
    ltS51_boxOk 4 ⟨2983, 2991, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_136 :
    ltS51_boxOk 4 ⟨2991, 2999, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_137 :
    ltS51_boxOk 4 ⟨2999, 3007, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_138 :
    ltS51_boxOk 4 ⟨3007, 3015, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_139 :
    ltS51_boxOk 4 ⟨3015, 3023, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_140 :
    ltS51_boxOk 4 ⟨3023, 3031, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_141 :
    ltS51_boxOk 4 ⟨3031, 3039, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_142 :
    ltS51_boxOk 4 ⟨3039, 3047, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_143 :
    ltS51_boxOk 4 ⟨3047, 3055, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_144 :
    ltS51_boxOk 4 ⟨3055, 3063, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_145 :
    ltS51_boxOk 4 ⟨3063, 3071, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_146 :
    ltS51_boxOk 4 ⟨3071, 3079, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_147 :
    ltS51_boxOk 4 ⟨3079, 3087, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_148 :
    ltS51_boxOk 4 ⟨3087, 3095, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_149 :
    ltS51_boxOk 4 ⟨3095, 3103, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_150 :
    ltS51_boxOk 4 ⟨3103, 3111, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_151 :
    ltS51_boxOk 4 ⟨3111, 3119, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_152 :
    ltS51_boxOk 4 ⟨3119, 3127, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_153 :
    ltS51_boxOk 4 ⟨3127, 3135, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_154 :
    ltS51_boxOk 4 ⟨3135, 3143, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_155 :
    ltS51_boxOk 4 ⟨3143, 3151, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_156 :
    ltS51_boxOk 4 ⟨3151, 3159, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_157 :
    ltS51_boxOk 4 ⟨3159, 3167, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_158 :
    ltS51_boxOk 4 ⟨3167, 3175, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_159 :
    ltS51_boxOk 4 ⟨3175, 3183, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_160 :
    ltS51_boxOk 4 ⟨3183, 3191, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_161 :
    ltS51_boxOk 4 ⟨3191, 3199, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_162 :
    ltS51_boxOk 4 ⟨3199, 3207, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_163 :
    ltS51_boxOk 4 ⟨3207, 3215, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_164 :
    ltS51_boxOk 4 ⟨3215, 3223, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_165 :
    ltS51_boxOk 4 ⟨3223, 3231, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_166 :
    ltS51_boxOk 4 ⟨3231, 3239, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_167 :
    ltS51_boxOk 4 ⟨3239, 3247, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_168 :
    ltS51_boxOk 4 ⟨3247, 3255, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_169 :
    ltS51_boxOk 4 ⟨3255, 3263, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_170 :
    ltS51_boxOk 4 ⟨3263, 3271, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_171 :
    ltS51_boxOk 4 ⟨3271, 3279, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_172 :
    ltS51_boxOk 4 ⟨3279, 3287, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_173 :
    ltS51_boxOk 4 ⟨3287, 3295, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_174 :
    ltS51_boxOk 4 ⟨3295, 3303, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_175 :
    ltS51_boxOk 4 ⟨3303, 3311, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_176 :
    ltS51_boxOk 4 ⟨3311, 3319, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_177 :
    ltS51_boxOk 4 ⟨3319, 3327, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_178 :
    ltS51_boxOk 4 ⟨3327, 3335, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_179 :
    ltS51_boxOk 4 ⟨3335, 3343, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_180 :
    ltS51_boxOk 4 ⟨3343, 3351, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_181 :
    ltS51_boxOk 4 ⟨3351, 3359, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_182 :
    ltS51_boxOk 4 ⟨3359, 3367, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_183 :
    ltS51_boxOk 4 ⟨3367, 3375, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_184 :
    ltS51_boxOk 4 ⟨3375, 3383, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_185 :
    ltS51_boxOk 4 ⟨3383, 3391, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_186 :
    ltS51_boxOk 4 ⟨3391, 3399, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_187 :
    ltS51_boxOk 4 ⟨3399, 3407, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_188 :
    ltS51_boxOk 4 ⟨3407, 3415, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_189 :
    ltS51_boxOk 4 ⟨3415, 3423, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_190 :
    ltS51_boxOk 4 ⟨3423, 3431, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_191 :
    ltS51_boxOk 4 ⟨3431, 3439, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_192 :
    ltS51_boxOk 4 ⟨3439, 3447, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_193 :
    ltS51_boxOk 4 ⟨3447, 3455, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_194 :
    ltS51_boxOk 4 ⟨3455, 3463, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_195 :
    ltS51_boxOk 4 ⟨3463, 3471, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_196 :
    ltS51_boxOk 4 ⟨3471, 3479, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_197 :
    ltS51_boxOk 4 ⟨3479, 3487, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_198 :
    ltS51_boxOk 4 ⟨3487, 3495, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_199 :
    ltS51_boxOk 4 ⟨3495, 3503, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_200 :
    ltS51_boxOk 4 ⟨3503, 3511, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_201 :
    ltS51_boxOk 4 ⟨3511, 3519, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_202 :
    ltS51_boxOk 4 ⟨3519, 3527, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_203 :
    ltS51_boxOk 4 ⟨3527, 3535, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_204 :
    ltS51_boxOk 4 ⟨3535, 3543, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_205 :
    ltS51_boxOk 4 ⟨3543, 3551, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_206 :
    ltS51_boxOk 4 ⟨3551, 3559, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_207 :
    ltS51_boxOk 4 ⟨3559, 3567, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_208 :
    ltS51_boxOk 4 ⟨3567, 3575, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_209 :
    ltS51_boxOk 4 ⟨3575, 3583, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_210 :
    ltS51_boxOk 4 ⟨3583, 3591, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_211 :
    ltS51_boxOk 4 ⟨3591, 3599, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_212 :
    ltS51_boxOk 4 ⟨3599, 3607, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_213 :
    ltS51_boxOk 4 ⟨3607, 3615, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_214 :
    ltS51_boxOk 4 ⟨3615, 3623, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_215 :
    ltS51_boxOk 4 ⟨3623, 3631, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_216 :
    ltS51_boxOk 4 ⟨3631, 3639, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_217 :
    ltS51_boxOk 4 ⟨3639, 3647, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_218 :
    ltS51_boxOk 4 ⟨3647, 3655, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_219 :
    ltS51_boxOk 4 ⟨3655, 3663, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_220 :
    ltS51_boxOk 4 ⟨3663, 3671, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_221 :
    ltS51_boxOk 4 ⟨3671, 3679, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_222 :
    ltS51_boxOk 4 ⟨3679, 3687, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_223 :
    ltS51_boxOk 4 ⟨3687, 3695, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_224 :
    ltS51_boxOk 4 ⟨3695, 3703, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_225 :
    ltS51_boxOk 4 ⟨3703, 3711, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_226 :
    ltS51_boxOk 4 ⟨3711, 3719, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_227 :
    ltS51_boxOk 4 ⟨3719, 3727, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_228 :
    ltS51_boxOk 4 ⟨3727, 3735, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_229 :
    ltS51_boxOk 4 ⟨3735, 3743, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_230 :
    ltS51_boxOk 4 ⟨3743, 3751, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_231 :
    ltS51_boxOk 4 ⟨3751, 3759, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_232 :
    ltS51_boxOk 4 ⟨3759, 3767, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_233 :
    ltS51_boxOk 4 ⟨3767, 3775, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_234 :
    ltS51_boxOk 4 ⟨3775, 3783, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_235 :
    ltS51_boxOk 4 ⟨3783, 3791, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_236 :
    ltS51_boxOk 4 ⟨3791, 3799, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_237 :
    ltS51_boxOk 4 ⟨3799, 3807, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_238 :
    ltS51_boxOk 4 ⟨3807, 3815, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_239 :
    ltS51_boxOk 4 ⟨3815, 3823, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_240 :
    ltS51_boxOk 4 ⟨3823, 3831, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_241 :
    ltS51_boxOk 4 ⟨3831, 3839, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_242 :
    ltS51_boxOk 4 ⟨3839, 3847, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_243 :
    ltS51_boxOk 4 ⟨3847, 3855, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_244 :
    ltS51_boxOk 4 ⟨3855, 3863, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_245 :
    ltS51_boxOk 4 ⟨3863, 3871, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_246 :
    ltS51_boxOk 4 ⟨3871, 3879, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_247 :
    ltS51_boxOk 4 ⟨3879, 3887, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_248 :
    ltS51_boxOk 4 ⟨3887, 3895, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_249 :
    ltS51_boxOk 4 ⟨3895, 3903, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_250 :
    ltS51_boxOk 4 ⟨3903, 3911, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_251 :
    ltS51_boxOk 4 ⟨3911, 3919, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_252 :
    ltS51_boxOk 4 ⟨3919, 3927, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_253 :
    ltS51_boxOk 4 ⟨3927, 3935, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_254 :
    ltS51_boxOk 4 ⟨3935, 3943, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_255 :
    ltS51_boxOk 4 ⟨3943, 3951, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_256 :
    ltS51_boxOk 4 ⟨3951, 3967, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_257 :
    ltS51_boxOk 4 ⟨3967, 3983, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_258 :
    ltS51_boxOk 4 ⟨3983, 3999, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_259 :
    ltS51_boxOk 4 ⟨3999, 4015, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_260 :
    ltS51_boxOk 4 ⟨4015, 4031, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_261 :
    ltS51_boxOk 4 ⟨4031, 4047, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_262 :
    ltS51_boxOk 4 ⟨4047, 4063, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_263 :
    ltS51_boxOk 4 ⟨4063, 4079, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_264 :
    ltS51_boxOk 4 ⟨4079, 4095, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_265 :
    ltS51_boxOk 4 ⟨4095, 4111, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_266 :
    ltS51_boxOk 4 ⟨4111, 4127, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_267 :
    ltS51_boxOk 4 ⟨4127, 4143, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_268 :
    ltS51_boxOk 4 ⟨4143, 4159, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_269 :
    ltS51_boxOk 4 ⟨4159, 4175, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_270 :
    ltS51_boxOk 4 ⟨4175, 4191, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_271 :
    ltS51_boxOk 4 ⟨4191, 4207, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_272 :
    ltS51_boxOk 4 ⟨4207, 4223, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_273 :
    ltS51_boxOk 4 ⟨4223, 4239, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_274 :
    ltS51_boxOk 4 ⟨4239, 4255, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_275 :
    ltS51_boxOk 4 ⟨4255, 4271, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_276 :
    ltS51_boxOk 4 ⟨4271, 4287, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_277 :
    ltS51_boxOk 4 ⟨4287, 4303, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_278 :
    ltS51_boxOk 4 ⟨4303, 4319, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_279 :
    ltS51_boxOk 4 ⟨4319, 4335, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_280 :
    ltS51_boxOk 4 ⟨4335, 4351, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_281 :
    ltS51_boxOk 4 ⟨4351, 4367, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_282 :
    ltS51_boxOk 4 ⟨4367, 4399, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_283 :
    ltS51_boxOk 4 ⟨4399, 4431, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_284 :
    ltS51_boxOk 4 ⟨4431, 4463, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_285 :
    ltS51_boxOk 4 ⟨4463, 4495, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_286 :
    ltS51_boxOk 4 ⟨4495, 4527, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_287 :
    ltS51_boxOk 4 ⟨4527, 4559, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_288 :
    ltS51_boxOk 4 ⟨4559, 4591, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_289 :
    ltS51_boxOk 4 ⟨4591, 4623, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_290 :
    ltS51_boxOk 4 ⟨4623, 4655, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_291 :
    ltS51_boxOk 4 ⟨4655, 4687, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_292 :
    ltS51_boxOk 4 ⟨4687, 4719, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_293 :
    ltS51_boxOk 4 ⟨4719, 4751, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_294 :
    ltS51_boxOk 4 ⟨4751, 4783, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_295 :
    ltS51_boxOk 4 ⟨4783, 4815, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_296 :
    ltS51_boxOk 4 ⟨4815, 4847, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_297 :
    ltS51_boxOk 4 ⟨4847, 4879, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_298 :
    ltS51_boxOk 4 ⟨4879, 4911, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_299 :
    ltS51_boxOk 4 ⟨4911, 4943, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_300 :
    ltS51_boxOk 4 ⟨4943, 4975, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_301 :
    ltS51_boxOk 4 ⟨4975, 5007, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_302 :
    ltS51_boxOk 4 ⟨5007, 5071, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_303 :
    ltS51_boxOk 4 ⟨5071, 5135, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_304 :
    ltS51_boxOk 4 ⟨5135, 5199, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_305 :
    ltS51_boxOk 4 ⟨5199, 5263, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_306 :
    ltS51_boxOk 4 ⟨5263, 5327, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_307 :
    ltS51_boxOk 4 ⟨5327, 5391, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_308 :
    ltS51_boxOk 4 ⟨5391, 5455, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_309 :
    ltS51_boxOk 4 ⟨5455, 5519, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_310 :
    ltS51_boxOk 4 ⟨5519, 5583, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_311 :
    ltS51_boxOk 4 ⟨5583, 5647, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_312 :
    ltS51_boxOk 4 ⟨5647, 5711, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_313 :
    ltS51_boxOk 4 ⟨5711, 5775, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_314 :
    ltS51_boxOk 4 ⟨5775, 5839, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_315 :
    ltS51_boxOk 4 ⟨5839, 5903, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_316 :
    ltS51_boxOk 4 ⟨5903, 5967, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_317 :
    ltS51_boxOk 4 ⟨5967, 6031, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_318 :
    ltS51_boxOk 4 ⟨6031, 6095, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_319 :
    ltS51_boxOk 4 ⟨6095, 6223, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_320 :
    ltS51_boxOk 4 ⟨6223, 6351, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_321 :
    ltS51_boxOk 4 ⟨6351, 6479, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_322 :
    ltS51_boxOk 4 ⟨6479, 6607, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_323 :
    ltS51_boxOk 4 ⟨6607, 6735, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_324 :
    ltS51_boxOk 4 ⟨6735, 6863, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_325 :
    ltS51_boxOk 4 ⟨6863, 6991, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_326 :
    ltS51_boxOk 4 ⟨6991, 7119, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_327 :
    ltS51_boxOk 4 ⟨7119, 7247, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_328 :
    ltS51_boxOk 4 ⟨7247, 7375, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_329 :
    ltS51_boxOk 4 ⟨7375, 7503, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_330 :
    ltS51_boxOk 4 ⟨7503, 7631, 512, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_331 :
    ltS51_boxOk 4 ⟨7631, 7759, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_332 :
    ltS51_boxOk 4 ⟨7759, 7887, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_333 :
    ltS51_boxOk 4 ⟨7887, 8143, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_334 :
    ltS51_boxOk 4 ⟨8143, 8399, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_335 :
    ltS51_boxOk 4 ⟨8399, 8655, 512, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_336 :
    ltS51_boxOk 4 ⟨8655, 8911, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_337 :
    ltS51_boxOk 4 ⟨8911, 9167, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_338 :
    ltS51_boxOk 4 ⟨9167, 9423, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_339 :
    ltS51_boxOk 4 ⟨9423, 9679, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_340 :
    ltS51_boxOk 4 ⟨9679, 9935, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_341 :
    ltS51_boxOk 4 ⟨9935, 10191, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_342 :
    ltS51_boxOk 4 ⟨10191, 10447, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_343 :
    ltS51_boxOk 4 ⟨10447, 10703, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_344 :
    ltS51_boxOk 4 ⟨10703, 10959, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_345 :
    ltS51_boxOk 4 ⟨10959, 11215, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_346 :
    ltS51_boxOk 4 ⟨11215, 11727, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_347 :
    ltS51_boxOk 4 ⟨11727, 12239, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_348 :
    ltS51_boxOk 4 ⟨12239, 12751, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_349 :
    ltS51_boxOk 4 ⟨12751, 13263, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_350 :
    ltS51_boxOk 4 ⟨13263, 13775, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_351 :
    ltS51_boxOk 4 ⟨13775, 14287, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_352 :
    ltS51_boxOk 4 ⟨14287, 14799, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_353 :
    ltS51_boxOk 4 ⟨14799, 15311, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_354 :
    ltS51_boxOk 4 ⟨15311, 15823, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_355 :
    ltS51_boxOk 4 ⟨15823, 16335, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_356 :
    ltS51_boxOk 4 ⟨16335, 16847, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_357 :
    ltS51_boxOk 4 ⟨16847, 17871, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_358 :
    ltS51_boxOk 4 ⟨17871, 18895, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_359 :
    ltS51_boxOk 4 ⟨18895, 19919, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_360 :
    ltS51_boxOk 4 ⟨19919, 20943, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_361 :
    ltS51_boxOk 4 ⟨20943, 21967, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_362 :
    ltS51_boxOk 4 ⟨21967, 22991, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_363 :
    ltS51_boxOk 4 ⟨22991, 24015, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_364 :
    ltS51_boxOk 4 ⟨24015, 25039, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_365 :
    ltS51_boxOk 4 ⟨25039, 26063, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_366 :
    ltS51_boxOk 4 ⟨26063, 27087, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_367 :
    ltS51_boxOk 4 ⟨27087, 28111, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_368 :
    ltS51_boxOk 4 ⟨28111, 30159, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_369 :
    ltS51_boxOk 4 ⟨30159, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      2675 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      5 1 (ltS51_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_59 <|
  hr
private theorem ltS51_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      2911 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      2675 512 (ltS51_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_119 <|
  hr
private theorem ltS51_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      3343 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      2911 512 (ltS51_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_179 <|
  hr
private theorem ltS51_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      3823 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      3343 512 (ltS51_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_239 <|
  hr
private theorem ltS51_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      4943 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      3823 512 (ltS51_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_299 <|
  hr
private theorem ltS51_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      19919 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      4943 512 (ltS51_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_359 <|
  hr
private theorem ltS51_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      19919 512 ltS51_sp4_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp4_369 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS51_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      4 60 1
      5 1 ltS51_sp4_boxes = true :=
  ltS51_sp4_ok_s0 <|
  ltS51_sp4_ok_s1 <|
  ltS51_sp4_ok_s2 <|
  ltS51_sp4_ok_s3 <|
  ltS51_sp4_ok_s4 <|
  ltS51_sp4_ok_s5 <|
  ltS51_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
