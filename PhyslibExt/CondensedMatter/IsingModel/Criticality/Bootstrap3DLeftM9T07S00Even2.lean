/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S00Core

/-!
# Mixed Even Chunk 2 for `[0.516,0.5165]x[1.3975,1.39775]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t07s_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_00_ev4_0 :
    m9t07s_00_evBoxOk 4 ⟨2560, 2561, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_1 :
    m9t07s_00_evBoxOk 4 ⟨2561, 2563, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_2 :
    m9t07s_00_evBoxOk 4 ⟨2563, 2565, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_3 :
    m9t07s_00_evBoxOk 4 ⟨2565, 2567, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_4 :
    m9t07s_00_evBoxOk 4 ⟨2567, 2571, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_5 :
    m9t07s_00_evBoxOk 4 ⟨2571, 2575, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_6 :
    m9t07s_00_evBoxOk 4 ⟨2575, 2579, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_7 :
    m9t07s_00_evBoxOk 4 ⟨2579, 2583, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_8 :
    m9t07s_00_evBoxOk 4 ⟨2583, 2587, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_9 :
    m9t07s_00_evBoxOk 4 ⟨2587, 2591, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_10 :
    m9t07s_00_evBoxOk 4 ⟨2591, 2595, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_11 :
    m9t07s_00_evBoxOk 4 ⟨2595, 2599, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_12 :
    m9t07s_00_evBoxOk 4 ⟨2599, 2603, 512, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_13 :
    m9t07s_00_evBoxOk 4 ⟨2603, 2605, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_14 :
    m9t07s_00_evBoxOk 4 ⟨2605, 2607, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_15 :
    m9t07s_00_evBoxOk 4 ⟨2607, 2609, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_16 :
    m9t07s_00_evBoxOk 4 ⟨2609, 2611, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_17 :
    m9t07s_00_evBoxOk 4 ⟨2611, 2613, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_18 :
    m9t07s_00_evBoxOk 4 ⟨2613, 2615, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_19 :
    m9t07s_00_evBoxOk 4 ⟨2615, 2617, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_20 :
    m9t07s_00_evBoxOk 4 ⟨2617, 2619, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_21 :
    m9t07s_00_evBoxOk 4 ⟨2619, 2621, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_22 :
    m9t07s_00_evBoxOk 4 ⟨2621, 2623, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_23 :
    m9t07s_00_evBoxOk 4 ⟨2623, 2625, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_24 :
    m9t07s_00_evBoxOk 4 ⟨2625, 2627, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_25 :
    m9t07s_00_evBoxOk 4 ⟨2627, 2629, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_26 :
    m9t07s_00_evBoxOk 4 ⟨2629, 2631, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_27 :
    m9t07s_00_evBoxOk 4 ⟨2631, 2635, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_28 :
    m9t07s_00_evBoxOk 4 ⟨2635, 2639, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_29 :
    m9t07s_00_evBoxOk 4 ⟨2639, 2643, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_30 :
    m9t07s_00_evBoxOk 4 ⟨2643, 2647, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_31 :
    m9t07s_00_evBoxOk 4 ⟨2647, 2651, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_32 :
    m9t07s_00_evBoxOk 4 ⟨2651, 2655, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_33 :
    m9t07s_00_evBoxOk 4 ⟨2655, 2659, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_34 :
    m9t07s_00_evBoxOk 4 ⟨2659, 2663, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_35 :
    m9t07s_00_evBoxOk 4 ⟨2663, 2667, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_36 :
    m9t07s_00_evBoxOk 4 ⟨2667, 2671, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_37 :
    m9t07s_00_evBoxOk 4 ⟨2671, 2675, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_38 :
    m9t07s_00_evBoxOk 4 ⟨2675, 2679, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_39 :
    m9t07s_00_evBoxOk 4 ⟨2679, 2683, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_40 :
    m9t07s_00_evBoxOk 4 ⟨2683, 2687, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_41 :
    m9t07s_00_evBoxOk 4 ⟨2687, 2691, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_42 :
    m9t07s_00_evBoxOk 4 ⟨2691, 2695, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_43 :
    m9t07s_00_evBoxOk 4 ⟨2695, 2699, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_44 :
    m9t07s_00_evBoxOk 4 ⟨2699, 2703, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_45 :
    m9t07s_00_evBoxOk 4 ⟨2703, 2707, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_46 :
    m9t07s_00_evBoxOk 4 ⟨2707, 2711, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_47 :
    m9t07s_00_evBoxOk 4 ⟨2711, 2715, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_48 :
    m9t07s_00_evBoxOk 4 ⟨2715, 2719, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_49 :
    m9t07s_00_evBoxOk 4 ⟨2719, 2723, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_50 :
    m9t07s_00_evBoxOk 4 ⟨2723, 2727, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_51 :
    m9t07s_00_evBoxOk 4 ⟨2727, 2731, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_52 :
    m9t07s_00_evBoxOk 4 ⟨2731, 2735, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_53 :
    m9t07s_00_evBoxOk 4 ⟨2735, 2739, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_54 :
    m9t07s_00_evBoxOk 4 ⟨2739, 2743, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_55 :
    m9t07s_00_evBoxOk 4 ⟨2743, 2747, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_56 :
    m9t07s_00_evBoxOk 4 ⟨2747, 2751, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_57 :
    m9t07s_00_evBoxOk 4 ⟨2751, 2755, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_58 :
    m9t07s_00_evBoxOk 4 ⟨2755, 2759, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_59 :
    m9t07s_00_evBoxOk 4 ⟨2759, 2763, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_60 :
    m9t07s_00_evBoxOk 4 ⟨2763, 2767, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_61 :
    m9t07s_00_evBoxOk 4 ⟨2767, 2771, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_62 :
    m9t07s_00_evBoxOk 4 ⟨2771, 2775, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_63 :
    m9t07s_00_evBoxOk 4 ⟨2775, 2779, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_64 :
    m9t07s_00_evBoxOk 4 ⟨2779, 2783, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_65 :
    m9t07s_00_evBoxOk 4 ⟨2783, 2787, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_66 :
    m9t07s_00_evBoxOk 4 ⟨2787, 2791, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_67 :
    m9t07s_00_evBoxOk 4 ⟨2791, 2795, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_68 :
    m9t07s_00_evBoxOk 4 ⟨2795, 2799, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_69 :
    m9t07s_00_evBoxOk 4 ⟨2799, 2803, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_70 :
    m9t07s_00_evBoxOk 4 ⟨2803, 2807, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_71 :
    m9t07s_00_evBoxOk 4 ⟨2807, 2811, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_72 :
    m9t07s_00_evBoxOk 4 ⟨2811, 2815, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_73 :
    m9t07s_00_evBoxOk 4 ⟨2815, 2819, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_74 :
    m9t07s_00_evBoxOk 4 ⟨2819, 2823, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_75 :
    m9t07s_00_evBoxOk 4 ⟨2823, 2827, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_76 :
    m9t07s_00_evBoxOk 4 ⟨2827, 2831, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_77 :
    m9t07s_00_evBoxOk 4 ⟨2831, 2835, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_78 :
    m9t07s_00_evBoxOk 4 ⟨2835, 2839, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_79 :
    m9t07s_00_evBoxOk 4 ⟨2839, 2843, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_80 :
    m9t07s_00_evBoxOk 4 ⟨2843, 2847, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_81 :
    m9t07s_00_evBoxOk 4 ⟨2847, 2851, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_82 :
    m9t07s_00_evBoxOk 4 ⟨2851, 2855, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_83 :
    m9t07s_00_evBoxOk 4 ⟨2855, 2859, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_84 :
    m9t07s_00_evBoxOk 4 ⟨2859, 2863, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_85 :
    m9t07s_00_evBoxOk 4 ⟨2863, 2867, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_86 :
    m9t07s_00_evBoxOk 4 ⟨2867, 2871, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_87 :
    m9t07s_00_evBoxOk 4 ⟨2871, 2875, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_88 :
    m9t07s_00_evBoxOk 4 ⟨2875, 2879, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_89 :
    m9t07s_00_evBoxOk 4 ⟨2879, 2883, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_90 :
    m9t07s_00_evBoxOk 4 ⟨2883, 2887, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_91 :
    m9t07s_00_evBoxOk 4 ⟨2887, 2891, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_92 :
    m9t07s_00_evBoxOk 4 ⟨2891, 2899, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_93 :
    m9t07s_00_evBoxOk 4 ⟨2899, 2907, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_94 :
    m9t07s_00_evBoxOk 4 ⟨2907, 2915, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_95 :
    m9t07s_00_evBoxOk 4 ⟨2915, 2923, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_96 :
    m9t07s_00_evBoxOk 4 ⟨2923, 2931, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_97 :
    m9t07s_00_evBoxOk 4 ⟨2931, 2939, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_98 :
    m9t07s_00_evBoxOk 4 ⟨2939, 2947, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_99 :
    m9t07s_00_evBoxOk 4 ⟨2947, 2955, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_100 :
    m9t07s_00_evBoxOk 4 ⟨2955, 2963, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_101 :
    m9t07s_00_evBoxOk 4 ⟨2963, 2971, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_102 :
    m9t07s_00_evBoxOk 4 ⟨2971, 2979, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_103 :
    m9t07s_00_evBoxOk 4 ⟨2979, 2987, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_104 :
    m9t07s_00_evBoxOk 4 ⟨2987, 2995, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_105 :
    m9t07s_00_evBoxOk 4 ⟨2995, 3003, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_106 :
    m9t07s_00_evBoxOk 4 ⟨3003, 3011, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_107 :
    m9t07s_00_evBoxOk 4 ⟨3011, 3019, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_108 :
    m9t07s_00_evBoxOk 4 ⟨3019, 3027, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_109 :
    m9t07s_00_evBoxOk 4 ⟨3027, 3035, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_110 :
    m9t07s_00_evBoxOk 4 ⟨3035, 3043, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_111 :
    m9t07s_00_evBoxOk 4 ⟨3043, 3051, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_112 :
    m9t07s_00_evBoxOk 4 ⟨3051, 3059, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_113 :
    m9t07s_00_evBoxOk 4 ⟨3059, 3067, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_114 :
    m9t07s_00_evBoxOk 4 ⟨3067, 3075, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_115 :
    m9t07s_00_evBoxOk 4 ⟨3075, 3083, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_116 :
    m9t07s_00_evBoxOk 4 ⟨3083, 3091, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_117 :
    m9t07s_00_evBoxOk 4 ⟨3091, 3099, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_118 :
    m9t07s_00_evBoxOk 4 ⟨3099, 3107, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_119 :
    m9t07s_00_evBoxOk 4 ⟨3107, 3115, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_120 :
    m9t07s_00_evBoxOk 4 ⟨3115, 3123, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_121 :
    m9t07s_00_evBoxOk 4 ⟨3123, 3131, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_122 :
    m9t07s_00_evBoxOk 4 ⟨3131, 3139, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_123 :
    m9t07s_00_evBoxOk 4 ⟨3139, 3147, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_124 :
    m9t07s_00_evBoxOk 4 ⟨3147, 3155, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_125 :
    m9t07s_00_evBoxOk 4 ⟨3155, 3163, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_126 :
    m9t07s_00_evBoxOk 4 ⟨3163, 3171, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_127 :
    m9t07s_00_evBoxOk 4 ⟨3171, 3179, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_128 :
    m9t07s_00_evBoxOk 4 ⟨3179, 3187, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_129 :
    m9t07s_00_evBoxOk 4 ⟨3187, 3195, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_130 :
    m9t07s_00_evBoxOk 4 ⟨3195, 3203, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_131 :
    m9t07s_00_evBoxOk 4 ⟨3203, 3211, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_132 :
    m9t07s_00_evBoxOk 4 ⟨3211, 3219, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_133 :
    m9t07s_00_evBoxOk 4 ⟨3219, 3227, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_134 :
    m9t07s_00_evBoxOk 4 ⟨3227, 3235, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_135 :
    m9t07s_00_evBoxOk 4 ⟨3235, 3243, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_136 :
    m9t07s_00_evBoxOk 4 ⟨3243, 3251, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_137 :
    m9t07s_00_evBoxOk 4 ⟨3251, 3259, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_138 :
    m9t07s_00_evBoxOk 4 ⟨3259, 3267, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_139 :
    m9t07s_00_evBoxOk 4 ⟨3267, 3275, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_140 :
    m9t07s_00_evBoxOk 4 ⟨3275, 3283, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_141 :
    m9t07s_00_evBoxOk 4 ⟨3283, 3291, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_142 :
    m9t07s_00_evBoxOk 4 ⟨3291, 3299, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_143 :
    m9t07s_00_evBoxOk 4 ⟨3299, 3307, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_144 :
    m9t07s_00_evBoxOk 4 ⟨3307, 3315, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_145 :
    m9t07s_00_evBoxOk 4 ⟨3315, 3323, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_146 :
    m9t07s_00_evBoxOk 4 ⟨3323, 3331, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_147 :
    m9t07s_00_evBoxOk 4 ⟨3331, 3339, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_148 :
    m9t07s_00_evBoxOk 4 ⟨3339, 3347, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_149 :
    m9t07s_00_evBoxOk 4 ⟨3347, 3355, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_150 :
    m9t07s_00_evBoxOk 4 ⟨3355, 3363, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_151 :
    m9t07s_00_evBoxOk 4 ⟨3363, 3371, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_152 :
    m9t07s_00_evBoxOk 4 ⟨3371, 3379, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_153 :
    m9t07s_00_evBoxOk 4 ⟨3379, 3387, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_154 :
    m9t07s_00_evBoxOk 4 ⟨3387, 3395, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_155 :
    m9t07s_00_evBoxOk 4 ⟨3395, 3403, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_156 :
    m9t07s_00_evBoxOk 4 ⟨3403, 3411, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_157 :
    m9t07s_00_evBoxOk 4 ⟨3411, 3419, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_158 :
    m9t07s_00_evBoxOk 4 ⟨3419, 3427, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_159 :
    m9t07s_00_evBoxOk 4 ⟨3427, 3435, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_160 :
    m9t07s_00_evBoxOk 4 ⟨3435, 3443, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_161 :
    m9t07s_00_evBoxOk 4 ⟨3443, 3451, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_162 :
    m9t07s_00_evBoxOk 4 ⟨3451, 3459, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_163 :
    m9t07s_00_evBoxOk 4 ⟨3459, 3467, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_164 :
    m9t07s_00_evBoxOk 4 ⟨3467, 3475, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_165 :
    m9t07s_00_evBoxOk 4 ⟨3475, 3483, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_166 :
    m9t07s_00_evBoxOk 4 ⟨3483, 3491, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_167 :
    m9t07s_00_evBoxOk 4 ⟨3491, 3499, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_168 :
    m9t07s_00_evBoxOk 4 ⟨3499, 3507, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_169 :
    m9t07s_00_evBoxOk 4 ⟨3507, 3515, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_170 :
    m9t07s_00_evBoxOk 4 ⟨3515, 3523, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_171 :
    m9t07s_00_evBoxOk 4 ⟨3523, 3531, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_172 :
    m9t07s_00_evBoxOk 4 ⟨3531, 3539, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_173 :
    m9t07s_00_evBoxOk 4 ⟨3539, 3547, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_174 :
    m9t07s_00_evBoxOk 4 ⟨3547, 3555, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_175 :
    m9t07s_00_evBoxOk 4 ⟨3555, 3563, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_176 :
    m9t07s_00_evBoxOk 4 ⟨3563, 3571, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_177 :
    m9t07s_00_evBoxOk 4 ⟨3571, 3575, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_178 :
    m9t07s_00_evBoxOk 4 ⟨3575, 3579, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_179 :
    m9t07s_00_evBoxOk 4 ⟨3579, 3583, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_180 :
    m9t07s_00_evBoxOk 4 ⟨3583, 3587, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_181 :
    m9t07s_00_evBoxOk 4 ⟨3587, 3591, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_182 :
    m9t07s_00_evBoxOk 4 ⟨3591, 3595, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_183 :
    m9t07s_00_evBoxOk 4 ⟨3595, 3599, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_184 :
    m9t07s_00_evBoxOk 4 ⟨3599, 3603, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_185 :
    m9t07s_00_evBoxOk 4 ⟨3603, 3607, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_186 :
    m9t07s_00_evBoxOk 4 ⟨3607, 3611, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_187 :
    m9t07s_00_evBoxOk 4 ⟨3611, 3615, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_188 :
    m9t07s_00_evBoxOk 4 ⟨3615, 3619, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_189 :
    m9t07s_00_evBoxOk 4 ⟨3619, 3623, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_190 :
    m9t07s_00_evBoxOk 4 ⟨3623, 3627, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_191 :
    m9t07s_00_evBoxOk 4 ⟨3627, 3631, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_192 :
    m9t07s_00_evBoxOk 4 ⟨3631, 3635, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_193 :
    m9t07s_00_evBoxOk 4 ⟨3635, 3639, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_194 :
    m9t07s_00_evBoxOk 4 ⟨3639, 3643, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_195 :
    m9t07s_00_evBoxOk 4 ⟨3643, 3647, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_196 :
    m9t07s_00_evBoxOk 4 ⟨3647, 3651, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_197 :
    m9t07s_00_evBoxOk 4 ⟨3651, 3655, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_198 :
    m9t07s_00_evBoxOk 4 ⟨3655, 3659, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_199 :
    m9t07s_00_evBoxOk 4 ⟨3659, 3663, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_200 :
    m9t07s_00_evBoxOk 4 ⟨3663, 3667, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_201 :
    m9t07s_00_evBoxOk 4 ⟨3667, 3671, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_202 :
    m9t07s_00_evBoxOk 4 ⟨3671, 3675, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_203 :
    m9t07s_00_evBoxOk 4 ⟨3675, 3679, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_204 :
    m9t07s_00_evBoxOk 4 ⟨3679, 3683, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_205 :
    m9t07s_00_evBoxOk 4 ⟨3683, 3687, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_206 :
    m9t07s_00_evBoxOk 4 ⟨3687, 3691, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_207 :
    m9t07s_00_evBoxOk 4 ⟨3691, 3695, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_208 :
    m9t07s_00_evBoxOk 4 ⟨3695, 3699, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_209 :
    m9t07s_00_evBoxOk 4 ⟨3699, 3703, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_210 :
    m9t07s_00_evBoxOk 4 ⟨3703, 3707, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_211 :
    m9t07s_00_evBoxOk 4 ⟨3707, 3711, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_212 :
    m9t07s_00_evBoxOk 4 ⟨3711, 3715, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_213 :
    m9t07s_00_evBoxOk 4 ⟨3715, 3719, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_214 :
    m9t07s_00_evBoxOk 4 ⟨3719, 3723, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_215 :
    m9t07s_00_evBoxOk 4 ⟨3723, 3727, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_216 :
    m9t07s_00_evBoxOk 4 ⟨3727, 3731, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_217 :
    m9t07s_00_evBoxOk 4 ⟨3731, 3735, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_218 :
    m9t07s_00_evBoxOk 4 ⟨3735, 3739, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_219 :
    m9t07s_00_evBoxOk 4 ⟨3739, 3743, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_220 :
    m9t07s_00_evBoxOk 4 ⟨3743, 3747, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_221 :
    m9t07s_00_evBoxOk 4 ⟨3747, 3751, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_222 :
    m9t07s_00_evBoxOk 4 ⟨3751, 3755, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_223 :
    m9t07s_00_evBoxOk 4 ⟨3755, 3759, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_224 :
    m9t07s_00_evBoxOk 4 ⟨3759, 3763, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_225 :
    m9t07s_00_evBoxOk 4 ⟨3763, 3767, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_226 :
    m9t07s_00_evBoxOk 4 ⟨3767, 3771, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_227 :
    m9t07s_00_evBoxOk 4 ⟨3771, 3775, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_228 :
    m9t07s_00_evBoxOk 4 ⟨3775, 3779, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_229 :
    m9t07s_00_evBoxOk 4 ⟨3779, 3783, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_230 :
    m9t07s_00_evBoxOk 4 ⟨3783, 3787, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_231 :
    m9t07s_00_evBoxOk 4 ⟨3787, 3791, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_232 :
    m9t07s_00_evBoxOk 4 ⟨3791, 3795, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_233 :
    m9t07s_00_evBoxOk 4 ⟨3795, 3799, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_234 :
    m9t07s_00_evBoxOk 4 ⟨3799, 3803, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_235 :
    m9t07s_00_evBoxOk 4 ⟨3803, 3807, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_236 :
    m9t07s_00_evBoxOk 4 ⟨3807, 3811, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_237 :
    m9t07s_00_evBoxOk 4 ⟨3811, 3815, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_238 :
    m9t07s_00_evBoxOk 4 ⟨3815, 3819, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_239 :
    m9t07s_00_evBoxOk 4 ⟨3819, 3823, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_240 :
    m9t07s_00_evBoxOk 4 ⟨3823, 3827, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_241 :
    m9t07s_00_evBoxOk 4 ⟨3827, 3831, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_242 :
    m9t07s_00_evBoxOk 4 ⟨3831, 3835, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_243 :
    m9t07s_00_evBoxOk 4 ⟨3835, 3839, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_244 :
    m9t07s_00_evBoxOk 4 ⟨3839, 3843, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_245 :
    m9t07s_00_evBoxOk 4 ⟨3843, 3847, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_246 :
    m9t07s_00_evBoxOk 4 ⟨3847, 3851, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_247 :
    m9t07s_00_evBoxOk 4 ⟨3851, 3855, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_248 :
    m9t07s_00_evBoxOk 4 ⟨3855, 3859, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_249 :
    m9t07s_00_evBoxOk 4 ⟨3859, 3863, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_250 :
    m9t07s_00_evBoxOk 4 ⟨3863, 3867, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_251 :
    m9t07s_00_evBoxOk 4 ⟨3867, 3871, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_252 :
    m9t07s_00_evBoxOk 4 ⟨3871, 3875, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_253 :
    m9t07s_00_evBoxOk 4 ⟨3875, 3879, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_254 :
    m9t07s_00_evBoxOk 4 ⟨3879, 3883, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_255 :
    m9t07s_00_evBoxOk 4 ⟨3883, 3887, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_256 :
    m9t07s_00_evBoxOk 4 ⟨3887, 3891, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_257 :
    m9t07s_00_evBoxOk 4 ⟨3891, 3895, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_258 :
    m9t07s_00_evBoxOk 4 ⟨3895, 3899, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_259 :
    m9t07s_00_evBoxOk 4 ⟨3899, 3903, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_260 :
    m9t07s_00_evBoxOk 4 ⟨3903, 3907, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_261 :
    m9t07s_00_evBoxOk 4 ⟨3907, 3911, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_262 :
    m9t07s_00_evBoxOk 4 ⟨3911, 3915, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_263 :
    m9t07s_00_evBoxOk 4 ⟨3915, 3919, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_264 :
    m9t07s_00_evBoxOk 4 ⟨3919, 3923, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_265 :
    m9t07s_00_evBoxOk 4 ⟨3923, 3927, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_266 :
    m9t07s_00_evBoxOk 4 ⟨3927, 3931, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_267 :
    m9t07s_00_evBoxOk 4 ⟨3931, 3935, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_268 :
    m9t07s_00_evBoxOk 4 ⟨3935, 3939, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_269 :
    m9t07s_00_evBoxOk 4 ⟨3939, 3943, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_270 :
    m9t07s_00_evBoxOk 4 ⟨3943, 3947, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_271 :
    m9t07s_00_evBoxOk 4 ⟨3947, 3951, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_272 :
    m9t07s_00_evBoxOk 4 ⟨3951, 3955, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_273 :
    m9t07s_00_evBoxOk 4 ⟨3955, 3959, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_274 :
    m9t07s_00_evBoxOk 4 ⟨3959, 3963, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_275 :
    m9t07s_00_evBoxOk 4 ⟨3963, 3967, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_276 :
    m9t07s_00_evBoxOk 4 ⟨3967, 3971, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_277 :
    m9t07s_00_evBoxOk 4 ⟨3971, 3975, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_278 :
    m9t07s_00_evBoxOk 4 ⟨3975, 3979, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_279 :
    m9t07s_00_evBoxOk 4 ⟨3979, 3983, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_280 :
    m9t07s_00_evBoxOk 4 ⟨3983, 3987, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_281 :
    m9t07s_00_evBoxOk 4 ⟨3987, 3991, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_282 :
    m9t07s_00_evBoxOk 4 ⟨3991, 3995, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_283 :
    m9t07s_00_evBoxOk 4 ⟨3995, 3999, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_284 :
    m9t07s_00_evBoxOk 4 ⟨3999, 4003, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_285 :
    m9t07s_00_evBoxOk 4 ⟨4003, 4007, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_286 :
    m9t07s_00_evBoxOk 4 ⟨4007, 4011, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_287 :
    m9t07s_00_evBoxOk 4 ⟨4011, 4015, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_288 :
    m9t07s_00_evBoxOk 4 ⟨4015, 4019, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_289 :
    m9t07s_00_evBoxOk 4 ⟨4019, 4023, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_290 :
    m9t07s_00_evBoxOk 4 ⟨4023, 4027, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_291 :
    m9t07s_00_evBoxOk 4 ⟨4027, 4031, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_292 :
    m9t07s_00_evBoxOk 4 ⟨4031, 4035, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_293 :
    m9t07s_00_evBoxOk 4 ⟨4035, 4043, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_294 :
    m9t07s_00_evBoxOk 4 ⟨4043, 4051, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_295 :
    m9t07s_00_evBoxOk 4 ⟨4051, 4059, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_296 :
    m9t07s_00_evBoxOk 4 ⟨4059, 4067, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_297 :
    m9t07s_00_evBoxOk 4 ⟨4067, 4075, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_298 :
    m9t07s_00_evBoxOk 4 ⟨4075, 4083, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_299 :
    m9t07s_00_evBoxOk 4 ⟨4083, 4091, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_300 :
    m9t07s_00_evBoxOk 4 ⟨4091, 4099, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_301 :
    m9t07s_00_evBoxOk 4 ⟨4099, 4107, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_302 :
    m9t07s_00_evBoxOk 4 ⟨4107, 4115, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_303 :
    m9t07s_00_evBoxOk 4 ⟨4115, 4123, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_304 :
    m9t07s_00_evBoxOk 4 ⟨4123, 4131, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_305 :
    m9t07s_00_evBoxOk 4 ⟨4131, 4139, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_306 :
    m9t07s_00_evBoxOk 4 ⟨4139, 4147, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_307 :
    m9t07s_00_evBoxOk 4 ⟨4147, 4155, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_308 :
    m9t07s_00_evBoxOk 4 ⟨4155, 4163, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_309 :
    m9t07s_00_evBoxOk 4 ⟨4163, 4171, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_310 :
    m9t07s_00_evBoxOk 4 ⟨4171, 4179, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_311 :
    m9t07s_00_evBoxOk 4 ⟨4179, 4187, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_312 :
    m9t07s_00_evBoxOk 4 ⟨4187, 4195, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_313 :
    m9t07s_00_evBoxOk 4 ⟨4195, 4203, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_314 :
    m9t07s_00_evBoxOk 4 ⟨4203, 4211, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_315 :
    m9t07s_00_evBoxOk 4 ⟨4211, 4219, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_316 :
    m9t07s_00_evBoxOk 4 ⟨4219, 4227, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_317 :
    m9t07s_00_evBoxOk 4 ⟨4227, 4235, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_318 :
    m9t07s_00_evBoxOk 4 ⟨4235, 4243, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_319 :
    m9t07s_00_evBoxOk 4 ⟨4243, 4251, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_320 :
    m9t07s_00_evBoxOk 4 ⟨4251, 4259, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_321 :
    m9t07s_00_evBoxOk 4 ⟨4259, 4267, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_322 :
    m9t07s_00_evBoxOk 4 ⟨4267, 4275, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_323 :
    m9t07s_00_evBoxOk 4 ⟨4275, 4283, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_324 :
    m9t07s_00_evBoxOk 4 ⟨4283, 4299, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_325 :
    m9t07s_00_evBoxOk 4 ⟨4299, 4315, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_326 :
    m9t07s_00_evBoxOk 4 ⟨4315, 4331, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_327 :
    m9t07s_00_evBoxOk 4 ⟨4331, 4347, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_328 :
    m9t07s_00_evBoxOk 4 ⟨4347, 4363, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_329 :
    m9t07s_00_evBoxOk 4 ⟨4363, 4379, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_330 :
    m9t07s_00_evBoxOk 4 ⟨4379, 4395, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_331 :
    m9t07s_00_evBoxOk 4 ⟨4395, 4411, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_332 :
    m9t07s_00_evBoxOk 4 ⟨4411, 4427, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_333 :
    m9t07s_00_evBoxOk 4 ⟨4427, 4443, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_334 :
    m9t07s_00_evBoxOk 4 ⟨4443, 4459, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_335 :
    m9t07s_00_evBoxOk 4 ⟨4459, 4475, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_336 :
    m9t07s_00_evBoxOk 4 ⟨4475, 4491, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_337 :
    m9t07s_00_evBoxOk 4 ⟨4491, 4507, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_338 :
    m9t07s_00_evBoxOk 4 ⟨4507, 4523, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_339 :
    m9t07s_00_evBoxOk 4 ⟨4523, 4539, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_340 :
    m9t07s_00_evBoxOk 4 ⟨4539, 4555, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_341 :
    m9t07s_00_evBoxOk 4 ⟨4555, 4571, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_342 :
    m9t07s_00_evBoxOk 4 ⟨4571, 4587, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_343 :
    m9t07s_00_evBoxOk 4 ⟨4587, 4603, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_344 :
    m9t07s_00_evBoxOk 4 ⟨4603, 4619, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_345 :
    m9t07s_00_evBoxOk 4 ⟨4619, 4635, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_346 :
    m9t07s_00_evBoxOk 4 ⟨4635, 4651, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_347 :
    m9t07s_00_evBoxOk 4 ⟨4651, 4667, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_348 :
    m9t07s_00_evBoxOk 4 ⟨4667, 4683, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_349 :
    m9t07s_00_evBoxOk 4 ⟨4683, 4699, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_350 :
    m9t07s_00_evBoxOk 4 ⟨4699, 4715, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_351 :
    m9t07s_00_evBoxOk 4 ⟨4715, 4731, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_352 :
    m9t07s_00_evBoxOk 4 ⟨4731, 4747, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_353 :
    m9t07s_00_evBoxOk 4 ⟨4747, 4763, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_354 :
    m9t07s_00_evBoxOk 4 ⟨4763, 4779, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_355 :
    m9t07s_00_evBoxOk 4 ⟨4779, 4795, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_356 :
    m9t07s_00_evBoxOk 4 ⟨4795, 4811, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_357 :
    m9t07s_00_evBoxOk 4 ⟨4811, 4827, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_358 :
    m9t07s_00_evBoxOk 4 ⟨4827, 4843, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_359 :
    m9t07s_00_evBoxOk 4 ⟨4843, 4859, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_360 :
    m9t07s_00_evBoxOk 4 ⟨4859, 4875, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_361 :
    m9t07s_00_evBoxOk 4 ⟨4875, 4891, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_362 :
    m9t07s_00_evBoxOk 4 ⟨4891, 4907, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_363 :
    m9t07s_00_evBoxOk 4 ⟨4907, 4923, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_364 :
    m9t07s_00_evBoxOk 4 ⟨4923, 4939, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_365 :
    m9t07s_00_evBoxOk 4 ⟨4939, 4955, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_366 :
    m9t07s_00_evBoxOk 4 ⟨4955, 4971, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_367 :
    m9t07s_00_evBoxOk 4 ⟨4971, 4987, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_368 :
    m9t07s_00_evBoxOk 4 ⟨4987, 5003, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_369 :
    m9t07s_00_evBoxOk 4 ⟨5003, 5019, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_370 :
    m9t07s_00_evBoxOk 4 ⟨5019, 5035, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_371 :
    m9t07s_00_evBoxOk 4 ⟨5035, 5051, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_372 :
    m9t07s_00_evBoxOk 4 ⟨5051, 5067, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_373 :
    m9t07s_00_evBoxOk 4 ⟨5067, 5083, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_374 :
    m9t07s_00_evBoxOk 4 ⟨5083, 5099, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_375 :
    m9t07s_00_evBoxOk 4 ⟨5099, 5115, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_376 :
    m9t07s_00_evBoxOk 4 ⟨5115, 5131, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_377 :
    m9t07s_00_evBoxOk 4 ⟨5131, 5147, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_378 :
    m9t07s_00_evBoxOk 4 ⟨5147, 5163, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_379 :
    m9t07s_00_evBoxOk 4 ⟨5163, 5179, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_380 :
    m9t07s_00_evBoxOk 4 ⟨5179, 5195, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_381 :
    m9t07s_00_evBoxOk 4 ⟨5195, 5211, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_382 :
    m9t07s_00_evBoxOk 4 ⟨5211, 5227, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_383 :
    m9t07s_00_evBoxOk 4 ⟨5227, 5243, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_384 :
    m9t07s_00_evBoxOk 4 ⟨5243, 5259, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_385 :
    m9t07s_00_evBoxOk 4 ⟨5259, 5275, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_386 :
    m9t07s_00_evBoxOk 4 ⟨5275, 5291, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_387 :
    m9t07s_00_evBoxOk 4 ⟨5291, 5307, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_388 :
    m9t07s_00_evBoxOk 4 ⟨5307, 5323, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_389 :
    m9t07s_00_evBoxOk 4 ⟨5323, 5339, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_390 :
    m9t07s_00_evBoxOk 4 ⟨5339, 5355, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_391 :
    m9t07s_00_evBoxOk 4 ⟨5355, 5371, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_392 :
    m9t07s_00_evBoxOk 4 ⟨5371, 5387, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_393 :
    m9t07s_00_evBoxOk 4 ⟨5387, 5403, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_394 :
    m9t07s_00_evBoxOk 4 ⟨5403, 5419, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_395 :
    m9t07s_00_evBoxOk 4 ⟨5419, 5435, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_396 :
    m9t07s_00_evBoxOk 4 ⟨5435, 5451, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_397 :
    m9t07s_00_evBoxOk 4 ⟨5451, 5467, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_398 :
    m9t07s_00_evBoxOk 4 ⟨5467, 5483, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_399 :
    m9t07s_00_evBoxOk 4 ⟨5483, 5499, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_400 :
    m9t07s_00_evBoxOk 4 ⟨5499, 5515, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_401 :
    m9t07s_00_evBoxOk 4 ⟨5515, 5531, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_402 :
    m9t07s_00_evBoxOk 4 ⟨5531, 5547, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_403 :
    m9t07s_00_evBoxOk 4 ⟨5547, 5563, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_404 :
    m9t07s_00_evBoxOk 4 ⟨5563, 5579, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_405 :
    m9t07s_00_evBoxOk 4 ⟨5579, 5595, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_406 :
    m9t07s_00_evBoxOk 4 ⟨5595, 5611, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_407 :
    m9t07s_00_evBoxOk 4 ⟨5611, 5627, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_408 :
    m9t07s_00_evBoxOk 4 ⟨5627, 5643, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_409 :
    m9t07s_00_evBoxOk 4 ⟨5643, 5659, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_410 :
    m9t07s_00_evBoxOk 4 ⟨5659, 5691, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_411 :
    m9t07s_00_evBoxOk 4 ⟨5691, 5723, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_412 :
    m9t07s_00_evBoxOk 4 ⟨5723, 5755, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_413 :
    m9t07s_00_evBoxOk 4 ⟨5755, 5787, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_414 :
    m9t07s_00_evBoxOk 4 ⟨5787, 5819, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_415 :
    m9t07s_00_evBoxOk 4 ⟨5819, 5851, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_416 :
    m9t07s_00_evBoxOk 4 ⟨5851, 5883, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_417 :
    m9t07s_00_evBoxOk 4 ⟨5883, 5915, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_418 :
    m9t07s_00_evBoxOk 4 ⟨5915, 5947, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_419 :
    m9t07s_00_evBoxOk 4 ⟨5947, 5979, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_420 :
    m9t07s_00_evBoxOk 4 ⟨5979, 6011, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_421 :
    m9t07s_00_evBoxOk 4 ⟨6011, 6043, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_422 :
    m9t07s_00_evBoxOk 4 ⟨6043, 6075, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_423 :
    m9t07s_00_evBoxOk 4 ⟨6075, 6107, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_424 :
    m9t07s_00_evBoxOk 4 ⟨6107, 6139, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_425 :
    m9t07s_00_evBoxOk 4 ⟨6139, 6171, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_426 :
    m9t07s_00_evBoxOk 4 ⟨6171, 6203, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_427 :
    m9t07s_00_evBoxOk 4 ⟨6203, 6235, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_428 :
    m9t07s_00_evBoxOk 4 ⟨6235, 6299, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_429 :
    m9t07s_00_evBoxOk 4 ⟨6299, 6363, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_430 :
    m9t07s_00_evBoxOk 4 ⟨6363, 6427, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_431 :
    m9t07s_00_evBoxOk 4 ⟨6427, 6491, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_432 :
    m9t07s_00_evBoxOk 4 ⟨6491, 6555, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_433 :
    m9t07s_00_evBoxOk 4 ⟨6555, 6619, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_434 :
    m9t07s_00_evBoxOk 4 ⟨6619, 6683, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_435 :
    m9t07s_00_evBoxOk 4 ⟨6683, 6747, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_436 :
    m9t07s_00_evBoxOk 4 ⟨6747, 6811, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_437 :
    m9t07s_00_evBoxOk 4 ⟨6811, 6875, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_438 :
    m9t07s_00_evBoxOk 4 ⟨6875, 6939, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_439 :
    m9t07s_00_evBoxOk 4 ⟨6939, 7003, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_440 :
    m9t07s_00_evBoxOk 4 ⟨7003, 7067, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_441 :
    m9t07s_00_evBoxOk 4 ⟨7067, 7131, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_442 :
    m9t07s_00_evBoxOk 4 ⟨7131, 7195, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_443 :
    m9t07s_00_evBoxOk 4 ⟨7195, 7259, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_444 :
    m9t07s_00_evBoxOk 4 ⟨7259, 7323, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_445 :
    m9t07s_00_evBoxOk 4 ⟨7323, 7451, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_446 :
    m9t07s_00_evBoxOk 4 ⟨7451, 7579, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_447 :
    m9t07s_00_evBoxOk 4 ⟨7579, 7707, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_448 :
    m9t07s_00_evBoxOk 4 ⟨7707, 7835, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_449 :
    m9t07s_00_evBoxOk 4 ⟨7835, 7963, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_450 :
    m9t07s_00_evBoxOk 4 ⟨7963, 8091, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_451 :
    m9t07s_00_evBoxOk 4 ⟨8091, 8219, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_452 :
    m9t07s_00_evBoxOk 4 ⟨8219, 8347, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_453 :
    m9t07s_00_evBoxOk 4 ⟨8347, 8475, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_454 :
    m9t07s_00_evBoxOk 4 ⟨8475, 8603, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_455 :
    m9t07s_00_evBoxOk 4 ⟨8603, 8731, 512, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_456 :
    m9t07s_00_evBoxOk 4 ⟨8731, 8859, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_457 :
    m9t07s_00_evBoxOk 4 ⟨8859, 8987, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_458 :
    m9t07s_00_evBoxOk 4 ⟨8987, 9115, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_459 :
    m9t07s_00_evBoxOk 4 ⟨9115, 9243, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_460 :
    m9t07s_00_evBoxOk 4 ⟨9243, 9499, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_461 :
    m9t07s_00_evBoxOk 4 ⟨9499, 9755, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_462 :
    m9t07s_00_evBoxOk 4 ⟨9755, 10011, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_463 :
    m9t07s_00_evBoxOk 4 ⟨10011, 10267, 512, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_464 :
    m9t07s_00_evBoxOk 4 ⟨10267, 10523, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_465 :
    m9t07s_00_evBoxOk 4 ⟨10523, 10779, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_466 :
    m9t07s_00_evBoxOk 4 ⟨10779, 11035, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_467 :
    m9t07s_00_evBoxOk 4 ⟨11035, 11291, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_468 :
    m9t07s_00_evBoxOk 4 ⟨11291, 11547, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_469 :
    m9t07s_00_evBoxOk 4 ⟨11547, 11803, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_470 :
    m9t07s_00_evBoxOk 4 ⟨11803, 12059, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_471 :
    m9t07s_00_evBoxOk 4 ⟨12059, 12315, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_472 :
    m9t07s_00_evBoxOk 4 ⟨12315, 12571, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_473 :
    m9t07s_00_evBoxOk 4 ⟨12571, 12827, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_474 :
    m9t07s_00_evBoxOk 4 ⟨12827, 13083, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_475 :
    m9t07s_00_evBoxOk 4 ⟨13083, 13339, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_476 :
    m9t07s_00_evBoxOk 4 ⟨13339, 13595, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_477 :
    m9t07s_00_evBoxOk 4 ⟨13595, 13851, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_478 :
    m9t07s_00_evBoxOk 4 ⟨13851, 14363, 512, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_479 :
    m9t07s_00_evBoxOk 4 ⟨14363, 14875, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_480 :
    m9t07s_00_evBoxOk 4 ⟨14875, 15387, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_481 :
    m9t07s_00_evBoxOk 4 ⟨15387, 15899, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_482 :
    m9t07s_00_evBoxOk 4 ⟨15899, 16411, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_483 :
    m9t07s_00_evBoxOk 4 ⟨16411, 16923, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_484 :
    m9t07s_00_evBoxOk 4 ⟨16923, 17435, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_485 :
    m9t07s_00_evBoxOk 4 ⟨17435, 17947, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_486 :
    m9t07s_00_evBoxOk 4 ⟨17947, 18459, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_487 :
    m9t07s_00_evBoxOk 4 ⟨18459, 18971, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_488 :
    m9t07s_00_evBoxOk 4 ⟨18971, 19483, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_489 :
    m9t07s_00_evBoxOk 4 ⟨19483, 19995, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_490 :
    m9t07s_00_evBoxOk 4 ⟨19995, 20507, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_491 :
    m9t07s_00_evBoxOk 4 ⟨20507, 21019, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_492 :
    m9t07s_00_evBoxOk 4 ⟨21019, 21531, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_493 :
    m9t07s_00_evBoxOk 4 ⟨21531, 22043, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_494 :
    m9t07s_00_evBoxOk 4 ⟨22043, 22555, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_495 :
    m9t07s_00_evBoxOk 4 ⟨22555, 23067, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_496 :
    m9t07s_00_evBoxOk 4 ⟨23067, 23579, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_497 :
    m9t07s_00_evBoxOk 4 ⟨23579, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07s_00_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      2763 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      5 1 (m9t07s_00_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_59 <|
  hr
private theorem m9t07s_00_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      3115 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      2763 512 (m9t07s_00_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_119 <|
  hr
private theorem m9t07s_00_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      3583 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      3115 512 (m9t07s_00_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_179 <|
  hr
private theorem m9t07s_00_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      3823 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      3583 512 (m9t07s_00_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_239 <|
  hr
private theorem m9t07s_00_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      4091 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      3823 512 (m9t07s_00_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_299 <|
  hr
private theorem m9t07s_00_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      4859 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      4091 512 (m9t07s_00_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_359 <|
  hr
private theorem m9t07s_00_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      5979 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      4859 512 (m9t07s_00_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_419 <|
  hr
private theorem m9t07s_00_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      14875 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      5979 512 (m9t07s_00_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_479 <|
  hr
private theorem m9t07s_00_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      14875 512 m9t07s_00_ev4_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_ev4_497 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07s_00_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_m11 m9t07s_00_m12 m9t07s_00_m22
      m9t07s_00_m11Col m9t07s_00_m12Col m9t07s_00_m22Col
      m9t07s_00_hsI m9t07s_00_hσI m9t07s_00_heI
      4 48 1
      5 1 m9t07s_00_ev4_boxes = true :=
  m9t07s_00_ev4_ok_s0 <|
  m9t07s_00_ev4_ok_s1 <|
  m9t07s_00_ev4_ok_s2 <|
  m9t07s_00_ev4_ok_s3 <|
  m9t07s_00_ev4_ok_s4 <|
  m9t07s_00_ev4_ok_s5 <|
  m9t07s_00_ev4_ok_s6 <|
  m9t07s_00_ev4_ok_s7 <|
  m9t07s_00_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
