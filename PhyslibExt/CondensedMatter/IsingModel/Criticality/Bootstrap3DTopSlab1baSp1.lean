/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baCore

/-!
# Single-Correlator Spinning Continuum Chunk 1 for `[0.51805, 0.518225] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `top_1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1ba_sp4_0 :
    top_1ba_boxOk 4 ⟨2560, 2561, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_1 :
    top_1ba_boxOk 4 ⟨2561, 2563, 512, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_2 :
    top_1ba_boxOk 4 ⟨2563, 2565, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_3 :
    top_1ba_boxOk 4 ⟨2565, 2567, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_4 :
    top_1ba_boxOk 4 ⟨2567, 2569, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_5 :
    top_1ba_boxOk 4 ⟨2569, 2571, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_6 :
    top_1ba_boxOk 4 ⟨2571, 2573, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_7 :
    top_1ba_boxOk 4 ⟨2573, 2575, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_8 :
    top_1ba_boxOk 4 ⟨2575, 2579, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_9 :
    top_1ba_boxOk 4 ⟨2579, 2583, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_10 :
    top_1ba_boxOk 4 ⟨2583, 2587, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_11 :
    top_1ba_boxOk 4 ⟨2587, 2591, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_12 :
    top_1ba_boxOk 4 ⟨2591, 2595, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_13 :
    top_1ba_boxOk 4 ⟨2595, 2599, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_14 :
    top_1ba_boxOk 4 ⟨2599, 2603, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_15 :
    top_1ba_boxOk 4 ⟨2603, 2607, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_16 :
    top_1ba_boxOk 4 ⟨2607, 2611, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_17 :
    top_1ba_boxOk 4 ⟨2611, 2615, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_18 :
    top_1ba_boxOk 4 ⟨2615, 2619, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_19 :
    top_1ba_boxOk 4 ⟨2619, 2623, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_20 :
    top_1ba_boxOk 4 ⟨2623, 2627, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_21 :
    top_1ba_boxOk 4 ⟨2627, 2631, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_22 :
    top_1ba_boxOk 4 ⟨2631, 2635, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_23 :
    top_1ba_boxOk 4 ⟨2635, 2639, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_24 :
    top_1ba_boxOk 4 ⟨2639, 2643, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_25 :
    top_1ba_boxOk 4 ⟨2643, 2647, 512, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_26 :
    top_1ba_boxOk 4 ⟨2647, 2649, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_27 :
    top_1ba_boxOk 4 ⟨2649, 2651, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_28 :
    top_1ba_boxOk 4 ⟨2651, 2653, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_29 :
    top_1ba_boxOk 4 ⟨2653, 2655, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_30 :
    top_1ba_boxOk 4 ⟨2655, 2657, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_31 :
    top_1ba_boxOk 4 ⟨2657, 2659, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_32 :
    top_1ba_boxOk 4 ⟨2659, 2661, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_33 :
    top_1ba_boxOk 4 ⟨2661, 2663, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_34 :
    top_1ba_boxOk 4 ⟨2663, 2665, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_35 :
    top_1ba_boxOk 4 ⟨2665, 2667, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_36 :
    top_1ba_boxOk 4 ⟨2667, 2669, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_37 :
    top_1ba_boxOk 4 ⟨2669, 2671, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_38 :
    top_1ba_boxOk 4 ⟨2671, 2673, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_39 :
    top_1ba_boxOk 4 ⟨2673, 2675, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_40 :
    top_1ba_boxOk 4 ⟨2675, 2677, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_41 :
    top_1ba_boxOk 4 ⟨2677, 2679, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_42 :
    top_1ba_boxOk 4 ⟨2679, 2681, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_43 :
    top_1ba_boxOk 4 ⟨2681, 2683, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_44 :
    top_1ba_boxOk 4 ⟨2683, 2685, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_45 :
    top_1ba_boxOk 4 ⟨2685, 2687, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_46 :
    top_1ba_boxOk 4 ⟨2687, 2689, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_47 :
    top_1ba_boxOk 4 ⟨2689, 2691, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_48 :
    top_1ba_boxOk 4 ⟨2691, 2693, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_49 :
    top_1ba_boxOk 4 ⟨2693, 2695, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_50 :
    top_1ba_boxOk 4 ⟨2695, 2697, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_51 :
    top_1ba_boxOk 4 ⟨2697, 2699, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_52 :
    top_1ba_boxOk 4 ⟨2699, 2701, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_53 :
    top_1ba_boxOk 4 ⟨2701, 2703, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_54 :
    top_1ba_boxOk 4 ⟨2703, 2705, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_55 :
    top_1ba_boxOk 4 ⟨2705, 2707, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_56 :
    top_1ba_boxOk 4 ⟨2707, 2711, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_57 :
    top_1ba_boxOk 4 ⟨2711, 2715, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_58 :
    top_1ba_boxOk 4 ⟨2715, 2719, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_59 :
    top_1ba_boxOk 4 ⟨2719, 2723, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_60 :
    top_1ba_boxOk 4 ⟨2723, 2727, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_61 :
    top_1ba_boxOk 4 ⟨2727, 2731, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_62 :
    top_1ba_boxOk 4 ⟨2731, 2735, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_63 :
    top_1ba_boxOk 4 ⟨2735, 2739, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_64 :
    top_1ba_boxOk 4 ⟨2739, 2743, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_65 :
    top_1ba_boxOk 4 ⟨2743, 2747, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_66 :
    top_1ba_boxOk 4 ⟨2747, 2751, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_67 :
    top_1ba_boxOk 4 ⟨2751, 2755, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_68 :
    top_1ba_boxOk 4 ⟨2755, 2759, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_69 :
    top_1ba_boxOk 4 ⟨2759, 2763, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_70 :
    top_1ba_boxOk 4 ⟨2763, 2767, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_71 :
    top_1ba_boxOk 4 ⟨2767, 2771, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_72 :
    top_1ba_boxOk 4 ⟨2771, 2775, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_73 :
    top_1ba_boxOk 4 ⟨2775, 2779, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_74 :
    top_1ba_boxOk 4 ⟨2779, 2783, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_75 :
    top_1ba_boxOk 4 ⟨2783, 2787, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_76 :
    top_1ba_boxOk 4 ⟨2787, 2795, 512, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_77 :
    top_1ba_boxOk 4 ⟨2795, 2803, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_78 :
    top_1ba_boxOk 4 ⟨2803, 2811, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_79 :
    top_1ba_boxOk 4 ⟨2811, 2819, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_80 :
    top_1ba_boxOk 4 ⟨2819, 2827, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_81 :
    top_1ba_boxOk 4 ⟨2827, 2835, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_82 :
    top_1ba_boxOk 4 ⟨2835, 2843, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_83 :
    top_1ba_boxOk 4 ⟨2843, 2851, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_84 :
    top_1ba_boxOk 4 ⟨2851, 2859, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_85 :
    top_1ba_boxOk 4 ⟨2859, 2867, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_86 :
    top_1ba_boxOk 4 ⟨2867, 2875, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_87 :
    top_1ba_boxOk 4 ⟨2875, 2883, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_88 :
    top_1ba_boxOk 4 ⟨2883, 2891, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_89 :
    top_1ba_boxOk 4 ⟨2891, 2899, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_90 :
    top_1ba_boxOk 4 ⟨2899, 2907, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_91 :
    top_1ba_boxOk 4 ⟨2907, 2915, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_92 :
    top_1ba_boxOk 4 ⟨2915, 2923, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_93 :
    top_1ba_boxOk 4 ⟨2923, 2931, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_94 :
    top_1ba_boxOk 4 ⟨2931, 2939, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_95 :
    top_1ba_boxOk 4 ⟨2939, 2947, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_96 :
    top_1ba_boxOk 4 ⟨2947, 2955, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_97 :
    top_1ba_boxOk 4 ⟨2955, 2963, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_98 :
    top_1ba_boxOk 4 ⟨2963, 2971, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_99 :
    top_1ba_boxOk 4 ⟨2971, 2979, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_100 :
    top_1ba_boxOk 4 ⟨2979, 2987, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_101 :
    top_1ba_boxOk 4 ⟨2987, 2995, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_102 :
    top_1ba_boxOk 4 ⟨2995, 3011, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_103 :
    top_1ba_boxOk 4 ⟨3011, 3027, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_104 :
    top_1ba_boxOk 4 ⟨3027, 3043, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_105 :
    top_1ba_boxOk 4 ⟨3043, 3059, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_106 :
    top_1ba_boxOk 4 ⟨3059, 3075, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_107 :
    top_1ba_boxOk 4 ⟨3075, 3091, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_108 :
    top_1ba_boxOk 4 ⟨3091, 3107, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_109 :
    top_1ba_boxOk 4 ⟨3107, 3123, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_110 :
    top_1ba_boxOk 4 ⟨3123, 3139, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_111 :
    top_1ba_boxOk 4 ⟨3139, 3155, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_112 :
    top_1ba_boxOk 4 ⟨3155, 3171, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_113 :
    top_1ba_boxOk 4 ⟨3171, 3187, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_114 :
    top_1ba_boxOk 4 ⟨3187, 3203, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_115 :
    top_1ba_boxOk 4 ⟨3203, 3219, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_116 :
    top_1ba_boxOk 4 ⟨3219, 3235, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_117 :
    top_1ba_boxOk 4 ⟨3235, 3251, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_118 :
    top_1ba_boxOk 4 ⟨3251, 3267, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_119 :
    top_1ba_boxOk 4 ⟨3267, 3283, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_120 :
    top_1ba_boxOk 4 ⟨3283, 3299, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_121 :
    top_1ba_boxOk 4 ⟨3299, 3315, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_122 :
    top_1ba_boxOk 4 ⟨3315, 3331, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_123 :
    top_1ba_boxOk 4 ⟨3331, 3347, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_124 :
    top_1ba_boxOk 4 ⟨3347, 3363, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_125 :
    top_1ba_boxOk 4 ⟨3363, 3379, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_126 :
    top_1ba_boxOk 4 ⟨3379, 3395, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_127 :
    top_1ba_boxOk 4 ⟨3395, 3411, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_128 :
    top_1ba_boxOk 4 ⟨3411, 3427, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_129 :
    top_1ba_boxOk 4 ⟨3427, 3443, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_130 :
    top_1ba_boxOk 4 ⟨3443, 3459, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_131 :
    top_1ba_boxOk 4 ⟨3459, 3475, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_132 :
    top_1ba_boxOk 4 ⟨3475, 3491, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_133 :
    top_1ba_boxOk 4 ⟨3491, 3507, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_134 :
    top_1ba_boxOk 4 ⟨3507, 3523, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_135 :
    top_1ba_boxOk 4 ⟨3523, 3539, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_136 :
    top_1ba_boxOk 4 ⟨3539, 3555, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_137 :
    top_1ba_boxOk 4 ⟨3555, 3571, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_138 :
    top_1ba_boxOk 4 ⟨3571, 3587, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_139 :
    top_1ba_boxOk 4 ⟨3587, 3603, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_140 :
    top_1ba_boxOk 4 ⟨3603, 3619, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_141 :
    top_1ba_boxOk 4 ⟨3619, 3635, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_142 :
    top_1ba_boxOk 4 ⟨3635, 3651, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_143 :
    top_1ba_boxOk 4 ⟨3651, 3667, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_144 :
    top_1ba_boxOk 4 ⟨3667, 3675, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_145 :
    top_1ba_boxOk 4 ⟨3675, 3683, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_146 :
    top_1ba_boxOk 4 ⟨3683, 3691, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_147 :
    top_1ba_boxOk 4 ⟨3691, 3699, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_148 :
    top_1ba_boxOk 4 ⟨3699, 3707, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_149 :
    top_1ba_boxOk 4 ⟨3707, 3715, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_150 :
    top_1ba_boxOk 4 ⟨3715, 3723, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_151 :
    top_1ba_boxOk 4 ⟨3723, 3731, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_152 :
    top_1ba_boxOk 4 ⟨3731, 3739, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_153 :
    top_1ba_boxOk 4 ⟨3739, 3747, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_154 :
    top_1ba_boxOk 4 ⟨3747, 3755, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_155 :
    top_1ba_boxOk 4 ⟨3755, 3763, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_156 :
    top_1ba_boxOk 4 ⟨3763, 3771, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_157 :
    top_1ba_boxOk 4 ⟨3771, 3779, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_158 :
    top_1ba_boxOk 4 ⟨3779, 3787, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_159 :
    top_1ba_boxOk 4 ⟨3787, 3795, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_160 :
    top_1ba_boxOk 4 ⟨3795, 3803, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_161 :
    top_1ba_boxOk 4 ⟨3803, 3811, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_162 :
    top_1ba_boxOk 4 ⟨3811, 3819, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_163 :
    top_1ba_boxOk 4 ⟨3819, 3827, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_164 :
    top_1ba_boxOk 4 ⟨3827, 3835, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_165 :
    top_1ba_boxOk 4 ⟨3835, 3843, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_166 :
    top_1ba_boxOk 4 ⟨3843, 3851, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_167 :
    top_1ba_boxOk 4 ⟨3851, 3859, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_168 :
    top_1ba_boxOk 4 ⟨3859, 3863, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_169 :
    top_1ba_boxOk 4 ⟨3863, 3867, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_170 :
    top_1ba_boxOk 4 ⟨3867, 3871, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_171 :
    top_1ba_boxOk 4 ⟨3871, 3875, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_172 :
    top_1ba_boxOk 4 ⟨3875, 3879, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_173 :
    top_1ba_boxOk 4 ⟨3879, 3883, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_174 :
    top_1ba_boxOk 4 ⟨3883, 3887, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_175 :
    top_1ba_boxOk 4 ⟨3887, 3891, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_176 :
    top_1ba_boxOk 4 ⟨3891, 3895, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_177 :
    top_1ba_boxOk 4 ⟨3895, 3899, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_178 :
    top_1ba_boxOk 4 ⟨3899, 3903, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_179 :
    top_1ba_boxOk 4 ⟨3903, 3907, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_180 :
    top_1ba_boxOk 4 ⟨3907, 3911, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_181 :
    top_1ba_boxOk 4 ⟨3911, 3915, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_182 :
    top_1ba_boxOk 4 ⟨3915, 3919, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_183 :
    top_1ba_boxOk 4 ⟨3919, 3923, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_184 :
    top_1ba_boxOk 4 ⟨3923, 3927, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_185 :
    top_1ba_boxOk 4 ⟨3927, 3931, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_186 :
    top_1ba_boxOk 4 ⟨3931, 3935, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_187 :
    top_1ba_boxOk 4 ⟨3935, 3939, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_188 :
    top_1ba_boxOk 4 ⟨3939, 3943, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_189 :
    top_1ba_boxOk 4 ⟨3943, 3947, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_190 :
    top_1ba_boxOk 4 ⟨3947, 3951, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_191 :
    top_1ba_boxOk 4 ⟨3951, 3959, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_192 :
    top_1ba_boxOk 4 ⟨3959, 3967, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_193 :
    top_1ba_boxOk 4 ⟨3967, 3975, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_194 :
    top_1ba_boxOk 4 ⟨3975, 3983, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_195 :
    top_1ba_boxOk 4 ⟨3983, 3991, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_196 :
    top_1ba_boxOk 4 ⟨3991, 3999, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_197 :
    top_1ba_boxOk 4 ⟨3999, 4007, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_198 :
    top_1ba_boxOk 4 ⟨4007, 4015, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_199 :
    top_1ba_boxOk 4 ⟨4015, 4023, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_200 :
    top_1ba_boxOk 4 ⟨4023, 4031, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_201 :
    top_1ba_boxOk 4 ⟨4031, 4039, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_202 :
    top_1ba_boxOk 4 ⟨4039, 4047, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_203 :
    top_1ba_boxOk 4 ⟨4047, 4055, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_204 :
    top_1ba_boxOk 4 ⟨4055, 4063, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_205 :
    top_1ba_boxOk 4 ⟨4063, 4071, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_206 :
    top_1ba_boxOk 4 ⟨4071, 4079, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_207 :
    top_1ba_boxOk 4 ⟨4079, 4095, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_208 :
    top_1ba_boxOk 4 ⟨4095, 4111, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_209 :
    top_1ba_boxOk 4 ⟨4111, 4127, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_210 :
    top_1ba_boxOk 4 ⟨4127, 4143, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_211 :
    top_1ba_boxOk 4 ⟨4143, 4159, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_212 :
    top_1ba_boxOk 4 ⟨4159, 4175, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_213 :
    top_1ba_boxOk 4 ⟨4175, 4191, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_214 :
    top_1ba_boxOk 4 ⟨4191, 4207, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_215 :
    top_1ba_boxOk 4 ⟨4207, 4223, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_216 :
    top_1ba_boxOk 4 ⟨4223, 4239, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_217 :
    top_1ba_boxOk 4 ⟨4239, 4255, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_218 :
    top_1ba_boxOk 4 ⟨4255, 4271, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_219 :
    top_1ba_boxOk 4 ⟨4271, 4287, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_220 :
    top_1ba_boxOk 4 ⟨4287, 4303, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_221 :
    top_1ba_boxOk 4 ⟨4303, 4319, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_222 :
    top_1ba_boxOk 4 ⟨4319, 4335, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_223 :
    top_1ba_boxOk 4 ⟨4335, 4367, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_224 :
    top_1ba_boxOk 4 ⟨4367, 4399, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_225 :
    top_1ba_boxOk 4 ⟨4399, 4431, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_226 :
    top_1ba_boxOk 4 ⟨4431, 4463, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_227 :
    top_1ba_boxOk 4 ⟨4463, 4495, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_228 :
    top_1ba_boxOk 4 ⟨4495, 4527, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_229 :
    top_1ba_boxOk 4 ⟨4527, 4559, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_230 :
    top_1ba_boxOk 4 ⟨4559, 4591, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_231 :
    top_1ba_boxOk 4 ⟨4591, 4623, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_232 :
    top_1ba_boxOk 4 ⟨4623, 4655, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_233 :
    top_1ba_boxOk 4 ⟨4655, 4687, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_234 :
    top_1ba_boxOk 4 ⟨4687, 4719, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_235 :
    top_1ba_boxOk 4 ⟨4719, 4751, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_236 :
    top_1ba_boxOk 4 ⟨4751, 4783, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_237 :
    top_1ba_boxOk 4 ⟨4783, 4815, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_238 :
    top_1ba_boxOk 4 ⟨4815, 4847, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_239 :
    top_1ba_boxOk 4 ⟨4847, 4879, 512, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_240 :
    top_1ba_boxOk 4 ⟨4879, 4943, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_241 :
    top_1ba_boxOk 4 ⟨4943, 5007, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_242 :
    top_1ba_boxOk 4 ⟨5007, 5071, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_243 :
    top_1ba_boxOk 4 ⟨5071, 5135, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_244 :
    top_1ba_boxOk 4 ⟨5135, 5199, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_245 :
    top_1ba_boxOk 4 ⟨5199, 5263, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_246 :
    top_1ba_boxOk 4 ⟨5263, 5327, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_247 :
    top_1ba_boxOk 4 ⟨5327, 5391, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_248 :
    top_1ba_boxOk 4 ⟨5391, 5455, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_249 :
    top_1ba_boxOk 4 ⟨5455, 5519, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_250 :
    top_1ba_boxOk 4 ⟨5519, 5583, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_251 :
    top_1ba_boxOk 4 ⟨5583, 5647, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_252 :
    top_1ba_boxOk 4 ⟨5647, 5711, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_253 :
    top_1ba_boxOk 4 ⟨5711, 5775, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_254 :
    top_1ba_boxOk 4 ⟨5775, 5839, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_255 :
    top_1ba_boxOk 4 ⟨5839, 5903, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_256 :
    top_1ba_boxOk 4 ⟨5903, 5967, 512, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_257 :
    top_1ba_boxOk 4 ⟨5967, 6095, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_258 :
    top_1ba_boxOk 4 ⟨6095, 6223, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_259 :
    top_1ba_boxOk 4 ⟨6223, 6351, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_260 :
    top_1ba_boxOk 4 ⟨6351, 6479, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_261 :
    top_1ba_boxOk 4 ⟨6479, 6607, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_262 :
    top_1ba_boxOk 4 ⟨6607, 6735, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_263 :
    top_1ba_boxOk 4 ⟨6735, 6863, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_264 :
    top_1ba_boxOk 4 ⟨6863, 6991, 512, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_265 :
    top_1ba_boxOk 4 ⟨6991, 7119, 512, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_266 :
    top_1ba_boxOk 4 ⟨7119, 7247, 512, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_267 :
    top_1ba_boxOk 4 ⟨7247, 7375, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_268 :
    top_1ba_boxOk 4 ⟨7375, 7503, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_269 :
    top_1ba_boxOk 4 ⟨7503, 7631, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_270 :
    top_1ba_boxOk 4 ⟨7631, 7759, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_271 :
    top_1ba_boxOk 4 ⟨7759, 7887, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_272 :
    top_1ba_boxOk 4 ⟨7887, 8015, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_273 :
    top_1ba_boxOk 4 ⟨8015, 8271, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_274 :
    top_1ba_boxOk 4 ⟨8271, 8527, 512, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_275 :
    top_1ba_boxOk 4 ⟨8527, 8783, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_276 :
    top_1ba_boxOk 4 ⟨8783, 9039, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_277 :
    top_1ba_boxOk 4 ⟨9039, 9295, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_278 :
    top_1ba_boxOk 4 ⟨9295, 9551, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_279 :
    top_1ba_boxOk 4 ⟨9551, 9807, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_280 :
    top_1ba_boxOk 4 ⟨9807, 10063, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_281 :
    top_1ba_boxOk 4 ⟨10063, 10319, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_282 :
    top_1ba_boxOk 4 ⟨10319, 10575, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_283 :
    top_1ba_boxOk 4 ⟨10575, 10831, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_284 :
    top_1ba_boxOk 4 ⟨10831, 11087, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_285 :
    top_1ba_boxOk 4 ⟨11087, 11343, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_286 :
    top_1ba_boxOk 4 ⟨11343, 11599, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_287 :
    top_1ba_boxOk 4 ⟨11599, 12111, 512, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_288 :
    top_1ba_boxOk 4 ⟨12111, 12623, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_289 :
    top_1ba_boxOk 4 ⟨12623, 13135, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_290 :
    top_1ba_boxOk 4 ⟨13135, 13647, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_291 :
    top_1ba_boxOk 4 ⟨13647, 14159, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_292 :
    top_1ba_boxOk 4 ⟨14159, 14671, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_293 :
    top_1ba_boxOk 4 ⟨14671, 15183, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_294 :
    top_1ba_boxOk 4 ⟨15183, 15695, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_295 :
    top_1ba_boxOk 4 ⟨15695, 16207, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_296 :
    top_1ba_boxOk 4 ⟨16207, 16719, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_297 :
    top_1ba_boxOk 4 ⟨16719, 17231, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_298 :
    top_1ba_boxOk 4 ⟨17231, 17743, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_299 :
    top_1ba_boxOk 4 ⟨17743, 18255, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_300 :
    top_1ba_boxOk 4 ⟨18255, 19279, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_301 :
    top_1ba_boxOk 4 ⟨19279, 20303, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_302 :
    top_1ba_boxOk 4 ⟨20303, 21327, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_303 :
    top_1ba_boxOk 4 ⟨21327, 22351, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_304 :
    top_1ba_boxOk 4 ⟨22351, 23375, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_305 :
    top_1ba_boxOk 4 ⟨23375, 24399, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_306 :
    top_1ba_boxOk 4 ⟨24399, 25423, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_307 :
    top_1ba_boxOk 4 ⟨25423, 26447, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_308 :
    top_1ba_boxOk 4 ⟨26447, 27471, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_309 :
    top_1ba_boxOk 4 ⟨27471, 28495, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_310 :
    top_1ba_boxOk 4 ⟨28495, 29519, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_311 :
    top_1ba_boxOk 4 ⟨29519, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      2723 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      5 1 (top_1ba_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_59 <|
  hr
private theorem top_1ba_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      3283 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      2723 512 (top_1ba_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_119 <|
  hr
private theorem top_1ba_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      3907 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      3283 512 (top_1ba_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_179 <|
  hr
private theorem top_1ba_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      4879 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      3907 512 (top_1ba_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_239 <|
  hr
private theorem top_1ba_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      18255 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      4879 512 (top_1ba_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_299 <|
  hr
private theorem top_1ba_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      18255 512 top_1ba_sp4_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp4_311 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_1ba_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      4 60 1
      5 1 top_1ba_sp4_boxes = true :=
  top_1ba_sp4_ok_s0 <|
  top_1ba_sp4_ok_s1 <|
  top_1ba_sp4_ok_s2 <|
  top_1ba_sp4_ok_s3 <|
  top_1ba_sp4_ok_s4 <|
  top_1ba_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
