/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0603Core

/-!
# Mixed Even Chunk 2 for `[0.515,0.516]x[1.3955,1.396]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t06_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_03_ev4_0 :
    m9t06_03_evBoxOk 4 ⟨2560, 2561, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_1 :
    m9t06_03_evBoxOk 4 ⟨2561, 2563, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_2 :
    m9t06_03_evBoxOk 4 ⟨2563, 2565, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_3 :
    m9t06_03_evBoxOk 4 ⟨2565, 2567, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_4 :
    m9t06_03_evBoxOk 4 ⟨2567, 2569, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_5 :
    m9t06_03_evBoxOk 4 ⟨2569, 2571, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_6 :
    m9t06_03_evBoxOk 4 ⟨2571, 2573, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_7 :
    m9t06_03_evBoxOk 4 ⟨2573, 2575, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_8 :
    m9t06_03_evBoxOk 4 ⟨2575, 2577, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_9 :
    m9t06_03_evBoxOk 4 ⟨2577, 2579, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_10 :
    m9t06_03_evBoxOk 4 ⟨2579, 2581, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_11 :
    m9t06_03_evBoxOk 4 ⟨2581, 2583, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_12 :
    m9t06_03_evBoxOk 4 ⟨2583, 2585, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_13 :
    m9t06_03_evBoxOk 4 ⟨2585, 2587, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_14 :
    m9t06_03_evBoxOk 4 ⟨2587, 2589, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_15 :
    m9t06_03_evBoxOk 4 ⟨2589, 2591, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_16 :
    m9t06_03_evBoxOk 4 ⟨2591, 2593, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_17 :
    m9t06_03_evBoxOk 4 ⟨2593, 2595, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_18 :
    m9t06_03_evBoxOk 4 ⟨2595, 2597, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_19 :
    m9t06_03_evBoxOk 4 ⟨2597, 2599, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_20 :
    m9t06_03_evBoxOk 4 ⟨2599, 2601, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_21 :
    m9t06_03_evBoxOk 4 ⟨2601, 2603, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_22 :
    m9t06_03_evBoxOk 4 ⟨2603, 2605, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_23 :
    m9t06_03_evBoxOk 4 ⟨2605, 2607, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_24 :
    m9t06_03_evBoxOk 4 ⟨2607, 2609, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_25 :
    m9t06_03_evBoxOk 4 ⟨2609, 2611, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_26 :
    m9t06_03_evBoxOk 4 ⟨2611, 2613, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_27 :
    m9t06_03_evBoxOk 4 ⟨2613, 2615, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_28 :
    m9t06_03_evBoxOk 4 ⟨2615, 2617, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_29 :
    m9t06_03_evBoxOk 4 ⟨2617, 2619, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_30 :
    m9t06_03_evBoxOk 4 ⟨2619, 2621, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_31 :
    m9t06_03_evBoxOk 4 ⟨2621, 2623, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_32 :
    m9t06_03_evBoxOk 4 ⟨2623, 2627, 512, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_33 :
    m9t06_03_evBoxOk 4 ⟨2627, 2631, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_34 :
    m9t06_03_evBoxOk 4 ⟨2631, 2635, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_35 :
    m9t06_03_evBoxOk 4 ⟨2635, 2639, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_36 :
    m9t06_03_evBoxOk 4 ⟨2639, 2643, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_37 :
    m9t06_03_evBoxOk 4 ⟨2643, 2647, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_38 :
    m9t06_03_evBoxOk 4 ⟨2647, 2651, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_39 :
    m9t06_03_evBoxOk 4 ⟨2651, 2655, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_40 :
    m9t06_03_evBoxOk 4 ⟨2655, 2659, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_41 :
    m9t06_03_evBoxOk 4 ⟨2659, 2663, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_42 :
    m9t06_03_evBoxOk 4 ⟨2663, 2667, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_43 :
    m9t06_03_evBoxOk 4 ⟨2667, 2671, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_44 :
    m9t06_03_evBoxOk 4 ⟨2671, 2675, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_45 :
    m9t06_03_evBoxOk 4 ⟨2675, 2679, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_46 :
    m9t06_03_evBoxOk 4 ⟨2679, 2683, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_47 :
    m9t06_03_evBoxOk 4 ⟨2683, 2687, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_48 :
    m9t06_03_evBoxOk 4 ⟨2687, 2691, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_49 :
    m9t06_03_evBoxOk 4 ⟨2691, 2695, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_50 :
    m9t06_03_evBoxOk 4 ⟨2695, 2699, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_51 :
    m9t06_03_evBoxOk 4 ⟨2699, 2703, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_52 :
    m9t06_03_evBoxOk 4 ⟨2703, 2707, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_53 :
    m9t06_03_evBoxOk 4 ⟨2707, 2711, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_54 :
    m9t06_03_evBoxOk 4 ⟨2711, 2715, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_55 :
    m9t06_03_evBoxOk 4 ⟨2715, 2719, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_56 :
    m9t06_03_evBoxOk 4 ⟨2719, 2723, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_57 :
    m9t06_03_evBoxOk 4 ⟨2723, 2727, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_58 :
    m9t06_03_evBoxOk 4 ⟨2727, 2731, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_59 :
    m9t06_03_evBoxOk 4 ⟨2731, 2735, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_60 :
    m9t06_03_evBoxOk 4 ⟨2735, 2739, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_61 :
    m9t06_03_evBoxOk 4 ⟨2739, 2743, 512, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_62 :
    m9t06_03_evBoxOk 4 ⟨2743, 2745, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_63 :
    m9t06_03_evBoxOk 4 ⟨2745, 2747, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_64 :
    m9t06_03_evBoxOk 4 ⟨2747, 2749, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_65 :
    m9t06_03_evBoxOk 4 ⟨2749, 2751, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_66 :
    m9t06_03_evBoxOk 4 ⟨2751, 2753, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_67 :
    m9t06_03_evBoxOk 4 ⟨2753, 2755, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_68 :
    m9t06_03_evBoxOk 4 ⟨2755, 2757, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_69 :
    m9t06_03_evBoxOk 4 ⟨2757, 2759, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_70 :
    m9t06_03_evBoxOk 4 ⟨2759, 2761, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_71 :
    m9t06_03_evBoxOk 4 ⟨2761, 2763, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_72 :
    m9t06_03_evBoxOk 4 ⟨2763, 2765, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_73 :
    m9t06_03_evBoxOk 4 ⟨2765, 2767, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_74 :
    m9t06_03_evBoxOk 4 ⟨2767, 2769, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_75 :
    m9t06_03_evBoxOk 4 ⟨2769, 2771, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_76 :
    m9t06_03_evBoxOk 4 ⟨2771, 2773, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_77 :
    m9t06_03_evBoxOk 4 ⟨2773, 2777, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_78 :
    m9t06_03_evBoxOk 4 ⟨2777, 2781, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_79 :
    m9t06_03_evBoxOk 4 ⟨2781, 2785, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_80 :
    m9t06_03_evBoxOk 4 ⟨2785, 2789, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_81 :
    m9t06_03_evBoxOk 4 ⟨2789, 2793, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_82 :
    m9t06_03_evBoxOk 4 ⟨2793, 2797, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_83 :
    m9t06_03_evBoxOk 4 ⟨2797, 2801, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_84 :
    m9t06_03_evBoxOk 4 ⟨2801, 2805, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_85 :
    m9t06_03_evBoxOk 4 ⟨2805, 2809, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_86 :
    m9t06_03_evBoxOk 4 ⟨2809, 2813, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_87 :
    m9t06_03_evBoxOk 4 ⟨2813, 2817, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_88 :
    m9t06_03_evBoxOk 4 ⟨2817, 2821, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_89 :
    m9t06_03_evBoxOk 4 ⟨2821, 2825, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_90 :
    m9t06_03_evBoxOk 4 ⟨2825, 2829, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_91 :
    m9t06_03_evBoxOk 4 ⟨2829, 2833, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_92 :
    m9t06_03_evBoxOk 4 ⟨2833, 2837, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_93 :
    m9t06_03_evBoxOk 4 ⟨2837, 2841, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_94 :
    m9t06_03_evBoxOk 4 ⟨2841, 2849, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_95 :
    m9t06_03_evBoxOk 4 ⟨2849, 2857, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_96 :
    m9t06_03_evBoxOk 4 ⟨2857, 2865, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_97 :
    m9t06_03_evBoxOk 4 ⟨2865, 2873, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_98 :
    m9t06_03_evBoxOk 4 ⟨2873, 2881, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_99 :
    m9t06_03_evBoxOk 4 ⟨2881, 2889, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_100 :
    m9t06_03_evBoxOk 4 ⟨2889, 2897, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_101 :
    m9t06_03_evBoxOk 4 ⟨2897, 2905, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_102 :
    m9t06_03_evBoxOk 4 ⟨2905, 2913, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_103 :
    m9t06_03_evBoxOk 4 ⟨2913, 2921, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_104 :
    m9t06_03_evBoxOk 4 ⟨2921, 2929, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_105 :
    m9t06_03_evBoxOk 4 ⟨2929, 2937, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_106 :
    m9t06_03_evBoxOk 4 ⟨2937, 2945, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_107 :
    m9t06_03_evBoxOk 4 ⟨2945, 2953, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_108 :
    m9t06_03_evBoxOk 4 ⟨2953, 2961, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_109 :
    m9t06_03_evBoxOk 4 ⟨2961, 2969, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_110 :
    m9t06_03_evBoxOk 4 ⟨2969, 2977, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_111 :
    m9t06_03_evBoxOk 4 ⟨2977, 2985, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_112 :
    m9t06_03_evBoxOk 4 ⟨2985, 2993, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_113 :
    m9t06_03_evBoxOk 4 ⟨2993, 3001, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_114 :
    m9t06_03_evBoxOk 4 ⟨3001, 3009, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_115 :
    m9t06_03_evBoxOk 4 ⟨3009, 3017, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_116 :
    m9t06_03_evBoxOk 4 ⟨3017, 3025, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_117 :
    m9t06_03_evBoxOk 4 ⟨3025, 3033, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_118 :
    m9t06_03_evBoxOk 4 ⟨3033, 3041, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_119 :
    m9t06_03_evBoxOk 4 ⟨3041, 3049, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_120 :
    m9t06_03_evBoxOk 4 ⟨3049, 3057, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_121 :
    m9t06_03_evBoxOk 4 ⟨3057, 3065, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_122 :
    m9t06_03_evBoxOk 4 ⟨3065, 3073, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_123 :
    m9t06_03_evBoxOk 4 ⟨3073, 3081, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_124 :
    m9t06_03_evBoxOk 4 ⟨3081, 3089, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_125 :
    m9t06_03_evBoxOk 4 ⟨3089, 3097, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_126 :
    m9t06_03_evBoxOk 4 ⟨3097, 3105, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_127 :
    m9t06_03_evBoxOk 4 ⟨3105, 3113, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_128 :
    m9t06_03_evBoxOk 4 ⟨3113, 3121, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_129 :
    m9t06_03_evBoxOk 4 ⟨3121, 3129, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_130 :
    m9t06_03_evBoxOk 4 ⟨3129, 3137, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_131 :
    m9t06_03_evBoxOk 4 ⟨3137, 3145, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_132 :
    m9t06_03_evBoxOk 4 ⟨3145, 3153, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_133 :
    m9t06_03_evBoxOk 4 ⟨3153, 3161, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_134 :
    m9t06_03_evBoxOk 4 ⟨3161, 3169, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_135 :
    m9t06_03_evBoxOk 4 ⟨3169, 3177, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_136 :
    m9t06_03_evBoxOk 4 ⟨3177, 3185, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_137 :
    m9t06_03_evBoxOk 4 ⟨3185, 3193, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_138 :
    m9t06_03_evBoxOk 4 ⟨3193, 3201, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_139 :
    m9t06_03_evBoxOk 4 ⟨3201, 3209, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_140 :
    m9t06_03_evBoxOk 4 ⟨3209, 3217, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_141 :
    m9t06_03_evBoxOk 4 ⟨3217, 3225, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_142 :
    m9t06_03_evBoxOk 4 ⟨3225, 3233, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_143 :
    m9t06_03_evBoxOk 4 ⟨3233, 3241, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_144 :
    m9t06_03_evBoxOk 4 ⟨3241, 3249, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_145 :
    m9t06_03_evBoxOk 4 ⟨3249, 3257, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_146 :
    m9t06_03_evBoxOk 4 ⟨3257, 3265, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_147 :
    m9t06_03_evBoxOk 4 ⟨3265, 3273, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_148 :
    m9t06_03_evBoxOk 4 ⟨3273, 3281, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_149 :
    m9t06_03_evBoxOk 4 ⟨3281, 3289, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_150 :
    m9t06_03_evBoxOk 4 ⟨3289, 3297, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_151 :
    m9t06_03_evBoxOk 4 ⟨3297, 3305, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_152 :
    m9t06_03_evBoxOk 4 ⟨3305, 3313, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_153 :
    m9t06_03_evBoxOk 4 ⟨3313, 3321, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_154 :
    m9t06_03_evBoxOk 4 ⟨3321, 3329, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_155 :
    m9t06_03_evBoxOk 4 ⟨3329, 3337, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_156 :
    m9t06_03_evBoxOk 4 ⟨3337, 3345, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_157 :
    m9t06_03_evBoxOk 4 ⟨3345, 3353, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_158 :
    m9t06_03_evBoxOk 4 ⟨3353, 3361, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_159 :
    m9t06_03_evBoxOk 4 ⟨3361, 3369, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_160 :
    m9t06_03_evBoxOk 4 ⟨3369, 3377, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_161 :
    m9t06_03_evBoxOk 4 ⟨3377, 3385, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_162 :
    m9t06_03_evBoxOk 4 ⟨3385, 3393, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_163 :
    m9t06_03_evBoxOk 4 ⟨3393, 3401, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_164 :
    m9t06_03_evBoxOk 4 ⟨3401, 3409, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_165 :
    m9t06_03_evBoxOk 4 ⟨3409, 3417, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_166 :
    m9t06_03_evBoxOk 4 ⟨3417, 3425, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_167 :
    m9t06_03_evBoxOk 4 ⟨3425, 3433, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_168 :
    m9t06_03_evBoxOk 4 ⟨3433, 3441, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_169 :
    m9t06_03_evBoxOk 4 ⟨3441, 3449, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_170 :
    m9t06_03_evBoxOk 4 ⟨3449, 3457, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_171 :
    m9t06_03_evBoxOk 4 ⟨3457, 3465, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_172 :
    m9t06_03_evBoxOk 4 ⟨3465, 3473, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_173 :
    m9t06_03_evBoxOk 4 ⟨3473, 3481, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_174 :
    m9t06_03_evBoxOk 4 ⟨3481, 3489, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_175 :
    m9t06_03_evBoxOk 4 ⟨3489, 3497, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_176 :
    m9t06_03_evBoxOk 4 ⟨3497, 3505, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_177 :
    m9t06_03_evBoxOk 4 ⟨3505, 3513, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_178 :
    m9t06_03_evBoxOk 4 ⟨3513, 3521, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_179 :
    m9t06_03_evBoxOk 4 ⟨3521, 3529, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_180 :
    m9t06_03_evBoxOk 4 ⟨3529, 3537, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_181 :
    m9t06_03_evBoxOk 4 ⟨3537, 3545, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_182 :
    m9t06_03_evBoxOk 4 ⟨3545, 3553, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_183 :
    m9t06_03_evBoxOk 4 ⟨3553, 3561, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_184 :
    m9t06_03_evBoxOk 4 ⟨3561, 3569, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_185 :
    m9t06_03_evBoxOk 4 ⟨3569, 3577, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_186 :
    m9t06_03_evBoxOk 4 ⟨3577, 3585, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_187 :
    m9t06_03_evBoxOk 4 ⟨3585, 3593, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_188 :
    m9t06_03_evBoxOk 4 ⟨3593, 3601, 512, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_189 :
    m9t06_03_evBoxOk 4 ⟨3601, 3605, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_190 :
    m9t06_03_evBoxOk 4 ⟨3605, 3609, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_191 :
    m9t06_03_evBoxOk 4 ⟨3609, 3613, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_192 :
    m9t06_03_evBoxOk 4 ⟨3613, 3617, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_193 :
    m9t06_03_evBoxOk 4 ⟨3617, 3621, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_194 :
    m9t06_03_evBoxOk 4 ⟨3621, 3625, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_195 :
    m9t06_03_evBoxOk 4 ⟨3625, 3629, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_196 :
    m9t06_03_evBoxOk 4 ⟨3629, 3633, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_197 :
    m9t06_03_evBoxOk 4 ⟨3633, 3637, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_198 :
    m9t06_03_evBoxOk 4 ⟨3637, 3641, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_199 :
    m9t06_03_evBoxOk 4 ⟨3641, 3645, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_200 :
    m9t06_03_evBoxOk 4 ⟨3645, 3649, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_201 :
    m9t06_03_evBoxOk 4 ⟨3649, 3653, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_202 :
    m9t06_03_evBoxOk 4 ⟨3653, 3657, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_203 :
    m9t06_03_evBoxOk 4 ⟨3657, 3661, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_204 :
    m9t06_03_evBoxOk 4 ⟨3661, 3665, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_205 :
    m9t06_03_evBoxOk 4 ⟨3665, 3669, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_206 :
    m9t06_03_evBoxOk 4 ⟨3669, 3673, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_207 :
    m9t06_03_evBoxOk 4 ⟨3673, 3677, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_208 :
    m9t06_03_evBoxOk 4 ⟨3677, 3681, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_209 :
    m9t06_03_evBoxOk 4 ⟨3681, 3685, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_210 :
    m9t06_03_evBoxOk 4 ⟨3685, 3689, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_211 :
    m9t06_03_evBoxOk 4 ⟨3689, 3693, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_212 :
    m9t06_03_evBoxOk 4 ⟨3693, 3697, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_213 :
    m9t06_03_evBoxOk 4 ⟨3697, 3701, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_214 :
    m9t06_03_evBoxOk 4 ⟨3701, 3705, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_215 :
    m9t06_03_evBoxOk 4 ⟨3705, 3709, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_216 :
    m9t06_03_evBoxOk 4 ⟨3709, 3713, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_217 :
    m9t06_03_evBoxOk 4 ⟨3713, 3717, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_218 :
    m9t06_03_evBoxOk 4 ⟨3717, 3721, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_219 :
    m9t06_03_evBoxOk 4 ⟨3721, 3725, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_220 :
    m9t06_03_evBoxOk 4 ⟨3725, 3729, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_221 :
    m9t06_03_evBoxOk 4 ⟨3729, 3733, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_222 :
    m9t06_03_evBoxOk 4 ⟨3733, 3737, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_223 :
    m9t06_03_evBoxOk 4 ⟨3737, 3741, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_224 :
    m9t06_03_evBoxOk 4 ⟨3741, 3745, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_225 :
    m9t06_03_evBoxOk 4 ⟨3745, 3749, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_226 :
    m9t06_03_evBoxOk 4 ⟨3749, 3753, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_227 :
    m9t06_03_evBoxOk 4 ⟨3753, 3757, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_228 :
    m9t06_03_evBoxOk 4 ⟨3757, 3761, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_229 :
    m9t06_03_evBoxOk 4 ⟨3761, 3765, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_230 :
    m9t06_03_evBoxOk 4 ⟨3765, 3769, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_231 :
    m9t06_03_evBoxOk 4 ⟨3769, 3773, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_232 :
    m9t06_03_evBoxOk 4 ⟨3773, 3777, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_233 :
    m9t06_03_evBoxOk 4 ⟨3777, 3781, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_234 :
    m9t06_03_evBoxOk 4 ⟨3781, 3785, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_235 :
    m9t06_03_evBoxOk 4 ⟨3785, 3789, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_236 :
    m9t06_03_evBoxOk 4 ⟨3789, 3793, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_237 :
    m9t06_03_evBoxOk 4 ⟨3793, 3797, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_238 :
    m9t06_03_evBoxOk 4 ⟨3797, 3801, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_239 :
    m9t06_03_evBoxOk 4 ⟨3801, 3805, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_240 :
    m9t06_03_evBoxOk 4 ⟨3805, 3809, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_241 :
    m9t06_03_evBoxOk 4 ⟨3809, 3813, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_242 :
    m9t06_03_evBoxOk 4 ⟨3813, 3817, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_243 :
    m9t06_03_evBoxOk 4 ⟨3817, 3821, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_244 :
    m9t06_03_evBoxOk 4 ⟨3821, 3825, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_245 :
    m9t06_03_evBoxOk 4 ⟨3825, 3829, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_246 :
    m9t06_03_evBoxOk 4 ⟨3829, 3833, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_247 :
    m9t06_03_evBoxOk 4 ⟨3833, 3837, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_248 :
    m9t06_03_evBoxOk 4 ⟨3837, 3841, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_249 :
    m9t06_03_evBoxOk 4 ⟨3841, 3845, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_250 :
    m9t06_03_evBoxOk 4 ⟨3845, 3849, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_251 :
    m9t06_03_evBoxOk 4 ⟨3849, 3853, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_252 :
    m9t06_03_evBoxOk 4 ⟨3853, 3857, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_253 :
    m9t06_03_evBoxOk 4 ⟨3857, 3861, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_254 :
    m9t06_03_evBoxOk 4 ⟨3861, 3865, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_255 :
    m9t06_03_evBoxOk 4 ⟨3865, 3869, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_256 :
    m9t06_03_evBoxOk 4 ⟨3869, 3873, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_257 :
    m9t06_03_evBoxOk 4 ⟨3873, 3877, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_258 :
    m9t06_03_evBoxOk 4 ⟨3877, 3881, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_259 :
    m9t06_03_evBoxOk 4 ⟨3881, 3885, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_260 :
    m9t06_03_evBoxOk 4 ⟨3885, 3889, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_261 :
    m9t06_03_evBoxOk 4 ⟨3889, 3893, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_262 :
    m9t06_03_evBoxOk 4 ⟨3893, 3897, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_263 :
    m9t06_03_evBoxOk 4 ⟨3897, 3901, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_264 :
    m9t06_03_evBoxOk 4 ⟨3901, 3905, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_265 :
    m9t06_03_evBoxOk 4 ⟨3905, 3909, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_266 :
    m9t06_03_evBoxOk 4 ⟨3909, 3913, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_267 :
    m9t06_03_evBoxOk 4 ⟨3913, 3917, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_268 :
    m9t06_03_evBoxOk 4 ⟨3917, 3921, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_269 :
    m9t06_03_evBoxOk 4 ⟨3921, 3925, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_270 :
    m9t06_03_evBoxOk 4 ⟨3925, 3929, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_271 :
    m9t06_03_evBoxOk 4 ⟨3929, 3933, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_272 :
    m9t06_03_evBoxOk 4 ⟨3933, 3937, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_273 :
    m9t06_03_evBoxOk 4 ⟨3937, 3941, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_274 :
    m9t06_03_evBoxOk 4 ⟨3941, 3945, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_275 :
    m9t06_03_evBoxOk 4 ⟨3945, 3949, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_276 :
    m9t06_03_evBoxOk 4 ⟨3949, 3953, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_277 :
    m9t06_03_evBoxOk 4 ⟨3953, 3957, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_278 :
    m9t06_03_evBoxOk 4 ⟨3957, 3961, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_279 :
    m9t06_03_evBoxOk 4 ⟨3961, 3965, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_280 :
    m9t06_03_evBoxOk 4 ⟨3965, 3969, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_281 :
    m9t06_03_evBoxOk 4 ⟨3969, 3973, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_282 :
    m9t06_03_evBoxOk 4 ⟨3973, 3977, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_283 :
    m9t06_03_evBoxOk 4 ⟨3977, 3981, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_284 :
    m9t06_03_evBoxOk 4 ⟨3981, 3985, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_285 :
    m9t06_03_evBoxOk 4 ⟨3985, 3989, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_286 :
    m9t06_03_evBoxOk 4 ⟨3989, 3993, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_287 :
    m9t06_03_evBoxOk 4 ⟨3993, 3997, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_288 :
    m9t06_03_evBoxOk 4 ⟨3997, 4001, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_289 :
    m9t06_03_evBoxOk 4 ⟨4001, 4005, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_290 :
    m9t06_03_evBoxOk 4 ⟨4005, 4009, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_291 :
    m9t06_03_evBoxOk 4 ⟨4009, 4013, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_292 :
    m9t06_03_evBoxOk 4 ⟨4013, 4017, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_293 :
    m9t06_03_evBoxOk 4 ⟨4017, 4021, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_294 :
    m9t06_03_evBoxOk 4 ⟨4021, 4025, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_295 :
    m9t06_03_evBoxOk 4 ⟨4025, 4029, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_296 :
    m9t06_03_evBoxOk 4 ⟨4029, 4033, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_297 :
    m9t06_03_evBoxOk 4 ⟨4033, 4037, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_298 :
    m9t06_03_evBoxOk 4 ⟨4037, 4041, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_299 :
    m9t06_03_evBoxOk 4 ⟨4041, 4045, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_300 :
    m9t06_03_evBoxOk 4 ⟨4045, 4049, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_301 :
    m9t06_03_evBoxOk 4 ⟨4049, 4053, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_302 :
    m9t06_03_evBoxOk 4 ⟨4053, 4057, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_303 :
    m9t06_03_evBoxOk 4 ⟨4057, 4061, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_304 :
    m9t06_03_evBoxOk 4 ⟨4061, 4065, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_305 :
    m9t06_03_evBoxOk 4 ⟨4065, 4069, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_306 :
    m9t06_03_evBoxOk 4 ⟨4069, 4073, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_307 :
    m9t06_03_evBoxOk 4 ⟨4073, 4077, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_308 :
    m9t06_03_evBoxOk 4 ⟨4077, 4081, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_309 :
    m9t06_03_evBoxOk 4 ⟨4081, 4085, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_310 :
    m9t06_03_evBoxOk 4 ⟨4085, 4089, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_311 :
    m9t06_03_evBoxOk 4 ⟨4089, 4093, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_312 :
    m9t06_03_evBoxOk 4 ⟨4093, 4097, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_313 :
    m9t06_03_evBoxOk 4 ⟨4097, 4101, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_314 :
    m9t06_03_evBoxOk 4 ⟨4101, 4105, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_315 :
    m9t06_03_evBoxOk 4 ⟨4105, 4109, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_316 :
    m9t06_03_evBoxOk 4 ⟨4109, 4113, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_317 :
    m9t06_03_evBoxOk 4 ⟨4113, 4117, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_318 :
    m9t06_03_evBoxOk 4 ⟨4117, 4121, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_319 :
    m9t06_03_evBoxOk 4 ⟨4121, 4125, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_320 :
    m9t06_03_evBoxOk 4 ⟨4125, 4129, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_321 :
    m9t06_03_evBoxOk 4 ⟨4129, 4133, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_322 :
    m9t06_03_evBoxOk 4 ⟨4133, 4137, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_323 :
    m9t06_03_evBoxOk 4 ⟨4137, 4145, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_324 :
    m9t06_03_evBoxOk 4 ⟨4145, 4153, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_325 :
    m9t06_03_evBoxOk 4 ⟨4153, 4161, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_326 :
    m9t06_03_evBoxOk 4 ⟨4161, 4169, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_327 :
    m9t06_03_evBoxOk 4 ⟨4169, 4177, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_328 :
    m9t06_03_evBoxOk 4 ⟨4177, 4185, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_329 :
    m9t06_03_evBoxOk 4 ⟨4185, 4193, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_330 :
    m9t06_03_evBoxOk 4 ⟨4193, 4201, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_331 :
    m9t06_03_evBoxOk 4 ⟨4201, 4209, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_332 :
    m9t06_03_evBoxOk 4 ⟨4209, 4217, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_333 :
    m9t06_03_evBoxOk 4 ⟨4217, 4225, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_334 :
    m9t06_03_evBoxOk 4 ⟨4225, 4233, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_335 :
    m9t06_03_evBoxOk 4 ⟨4233, 4241, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_336 :
    m9t06_03_evBoxOk 4 ⟨4241, 4249, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_337 :
    m9t06_03_evBoxOk 4 ⟨4249, 4257, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_338 :
    m9t06_03_evBoxOk 4 ⟨4257, 4265, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_339 :
    m9t06_03_evBoxOk 4 ⟨4265, 4273, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_340 :
    m9t06_03_evBoxOk 4 ⟨4273, 4281, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_341 :
    m9t06_03_evBoxOk 4 ⟨4281, 4289, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_342 :
    m9t06_03_evBoxOk 4 ⟨4289, 4297, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_343 :
    m9t06_03_evBoxOk 4 ⟨4297, 4305, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_344 :
    m9t06_03_evBoxOk 4 ⟨4305, 4313, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_345 :
    m9t06_03_evBoxOk 4 ⟨4313, 4321, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_346 :
    m9t06_03_evBoxOk 4 ⟨4321, 4329, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_347 :
    m9t06_03_evBoxOk 4 ⟨4329, 4337, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_348 :
    m9t06_03_evBoxOk 4 ⟨4337, 4345, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_349 :
    m9t06_03_evBoxOk 4 ⟨4345, 4353, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_350 :
    m9t06_03_evBoxOk 4 ⟨4353, 4361, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_351 :
    m9t06_03_evBoxOk 4 ⟨4361, 4369, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_352 :
    m9t06_03_evBoxOk 4 ⟨4369, 4377, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_353 :
    m9t06_03_evBoxOk 4 ⟨4377, 4385, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_354 :
    m9t06_03_evBoxOk 4 ⟨4385, 4393, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_355 :
    m9t06_03_evBoxOk 4 ⟨4393, 4401, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_356 :
    m9t06_03_evBoxOk 4 ⟨4401, 4409, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_357 :
    m9t06_03_evBoxOk 4 ⟨4409, 4417, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_358 :
    m9t06_03_evBoxOk 4 ⟨4417, 4425, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_359 :
    m9t06_03_evBoxOk 4 ⟨4425, 4433, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_360 :
    m9t06_03_evBoxOk 4 ⟨4433, 4441, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_361 :
    m9t06_03_evBoxOk 4 ⟨4441, 4449, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_362 :
    m9t06_03_evBoxOk 4 ⟨4449, 4457, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_363 :
    m9t06_03_evBoxOk 4 ⟨4457, 4465, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_364 :
    m9t06_03_evBoxOk 4 ⟨4465, 4473, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_365 :
    m9t06_03_evBoxOk 4 ⟨4473, 4481, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_366 :
    m9t06_03_evBoxOk 4 ⟨4481, 4489, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_367 :
    m9t06_03_evBoxOk 4 ⟨4489, 4497, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_368 :
    m9t06_03_evBoxOk 4 ⟨4497, 4505, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_369 :
    m9t06_03_evBoxOk 4 ⟨4505, 4513, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_370 :
    m9t06_03_evBoxOk 4 ⟨4513, 4521, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_371 :
    m9t06_03_evBoxOk 4 ⟨4521, 4529, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_372 :
    m9t06_03_evBoxOk 4 ⟨4529, 4537, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_373 :
    m9t06_03_evBoxOk 4 ⟨4537, 4545, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_374 :
    m9t06_03_evBoxOk 4 ⟨4545, 4553, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_375 :
    m9t06_03_evBoxOk 4 ⟨4553, 4561, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_376 :
    m9t06_03_evBoxOk 4 ⟨4561, 4569, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_377 :
    m9t06_03_evBoxOk 4 ⟨4569, 4577, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_378 :
    m9t06_03_evBoxOk 4 ⟨4577, 4585, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_379 :
    m9t06_03_evBoxOk 4 ⟨4585, 4593, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_380 :
    m9t06_03_evBoxOk 4 ⟨4593, 4601, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_381 :
    m9t06_03_evBoxOk 4 ⟨4601, 4609, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_382 :
    m9t06_03_evBoxOk 4 ⟨4609, 4617, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_383 :
    m9t06_03_evBoxOk 4 ⟨4617, 4625, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_384 :
    m9t06_03_evBoxOk 4 ⟨4625, 4633, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_385 :
    m9t06_03_evBoxOk 4 ⟨4633, 4641, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_386 :
    m9t06_03_evBoxOk 4 ⟨4641, 4649, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_387 :
    m9t06_03_evBoxOk 4 ⟨4649, 4657, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_388 :
    m9t06_03_evBoxOk 4 ⟨4657, 4665, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_389 :
    m9t06_03_evBoxOk 4 ⟨4665, 4673, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_390 :
    m9t06_03_evBoxOk 4 ⟨4673, 4681, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_391 :
    m9t06_03_evBoxOk 4 ⟨4681, 4689, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_392 :
    m9t06_03_evBoxOk 4 ⟨4689, 4697, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_393 :
    m9t06_03_evBoxOk 4 ⟨4697, 4705, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_394 :
    m9t06_03_evBoxOk 4 ⟨4705, 4713, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_395 :
    m9t06_03_evBoxOk 4 ⟨4713, 4721, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_396 :
    m9t06_03_evBoxOk 4 ⟨4721, 4729, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_397 :
    m9t06_03_evBoxOk 4 ⟨4729, 4737, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_398 :
    m9t06_03_evBoxOk 4 ⟨4737, 4745, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_399 :
    m9t06_03_evBoxOk 4 ⟨4745, 4753, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_400 :
    m9t06_03_evBoxOk 4 ⟨4753, 4761, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_401 :
    m9t06_03_evBoxOk 4 ⟨4761, 4769, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_402 :
    m9t06_03_evBoxOk 4 ⟨4769, 4777, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_403 :
    m9t06_03_evBoxOk 4 ⟨4777, 4785, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_404 :
    m9t06_03_evBoxOk 4 ⟨4785, 4793, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_405 :
    m9t06_03_evBoxOk 4 ⟨4793, 4801, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_406 :
    m9t06_03_evBoxOk 4 ⟨4801, 4809, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_407 :
    m9t06_03_evBoxOk 4 ⟨4809, 4817, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_408 :
    m9t06_03_evBoxOk 4 ⟨4817, 4825, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_409 :
    m9t06_03_evBoxOk 4 ⟨4825, 4833, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_410 :
    m9t06_03_evBoxOk 4 ⟨4833, 4841, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_411 :
    m9t06_03_evBoxOk 4 ⟨4841, 4849, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_412 :
    m9t06_03_evBoxOk 4 ⟨4849, 4857, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_413 :
    m9t06_03_evBoxOk 4 ⟨4857, 4865, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_414 :
    m9t06_03_evBoxOk 4 ⟨4865, 4873, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_415 :
    m9t06_03_evBoxOk 4 ⟨4873, 4881, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_416 :
    m9t06_03_evBoxOk 4 ⟨4881, 4889, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_417 :
    m9t06_03_evBoxOk 4 ⟨4889, 4897, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_418 :
    m9t06_03_evBoxOk 4 ⟨4897, 4905, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_419 :
    m9t06_03_evBoxOk 4 ⟨4905, 4913, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_420 :
    m9t06_03_evBoxOk 4 ⟨4913, 4921, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_421 :
    m9t06_03_evBoxOk 4 ⟨4921, 4929, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_422 :
    m9t06_03_evBoxOk 4 ⟨4929, 4937, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_423 :
    m9t06_03_evBoxOk 4 ⟨4937, 4945, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_424 :
    m9t06_03_evBoxOk 4 ⟨4945, 4953, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_425 :
    m9t06_03_evBoxOk 4 ⟨4953, 4961, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_426 :
    m9t06_03_evBoxOk 4 ⟨4961, 4969, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_427 :
    m9t06_03_evBoxOk 4 ⟨4969, 4977, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_428 :
    m9t06_03_evBoxOk 4 ⟨4977, 4985, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_429 :
    m9t06_03_evBoxOk 4 ⟨4985, 4993, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_430 :
    m9t06_03_evBoxOk 4 ⟨4993, 5001, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_431 :
    m9t06_03_evBoxOk 4 ⟨5001, 5009, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_432 :
    m9t06_03_evBoxOk 4 ⟨5009, 5017, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_433 :
    m9t06_03_evBoxOk 4 ⟨5017, 5025, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_434 :
    m9t06_03_evBoxOk 4 ⟨5025, 5033, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_435 :
    m9t06_03_evBoxOk 4 ⟨5033, 5041, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_436 :
    m9t06_03_evBoxOk 4 ⟨5041, 5049, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_437 :
    m9t06_03_evBoxOk 4 ⟨5049, 5057, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_438 :
    m9t06_03_evBoxOk 4 ⟨5057, 5065, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_439 :
    m9t06_03_evBoxOk 4 ⟨5065, 5073, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_440 :
    m9t06_03_evBoxOk 4 ⟨5073, 5081, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_441 :
    m9t06_03_evBoxOk 4 ⟨5081, 5089, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_442 :
    m9t06_03_evBoxOk 4 ⟨5089, 5097, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_443 :
    m9t06_03_evBoxOk 4 ⟨5097, 5105, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_444 :
    m9t06_03_evBoxOk 4 ⟨5105, 5113, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_445 :
    m9t06_03_evBoxOk 4 ⟨5113, 5121, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_446 :
    m9t06_03_evBoxOk 4 ⟨5121, 5129, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_447 :
    m9t06_03_evBoxOk 4 ⟨5129, 5137, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_448 :
    m9t06_03_evBoxOk 4 ⟨5137, 5145, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_449 :
    m9t06_03_evBoxOk 4 ⟨5145, 5153, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_450 :
    m9t06_03_evBoxOk 4 ⟨5153, 5161, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_451 :
    m9t06_03_evBoxOk 4 ⟨5161, 5169, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_452 :
    m9t06_03_evBoxOk 4 ⟨5169, 5177, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_453 :
    m9t06_03_evBoxOk 4 ⟨5177, 5185, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_454 :
    m9t06_03_evBoxOk 4 ⟨5185, 5193, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_455 :
    m9t06_03_evBoxOk 4 ⟨5193, 5201, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_456 :
    m9t06_03_evBoxOk 4 ⟨5201, 5209, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_457 :
    m9t06_03_evBoxOk 4 ⟨5209, 5217, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_458 :
    m9t06_03_evBoxOk 4 ⟨5217, 5225, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_459 :
    m9t06_03_evBoxOk 4 ⟨5225, 5233, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_460 :
    m9t06_03_evBoxOk 4 ⟨5233, 5241, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_461 :
    m9t06_03_evBoxOk 4 ⟨5241, 5249, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_462 :
    m9t06_03_evBoxOk 4 ⟨5249, 5257, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_463 :
    m9t06_03_evBoxOk 4 ⟨5257, 5265, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_464 :
    m9t06_03_evBoxOk 4 ⟨5265, 5273, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_465 :
    m9t06_03_evBoxOk 4 ⟨5273, 5281, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_466 :
    m9t06_03_evBoxOk 4 ⟨5281, 5289, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_467 :
    m9t06_03_evBoxOk 4 ⟨5289, 5297, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_468 :
    m9t06_03_evBoxOk 4 ⟨5297, 5305, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_469 :
    m9t06_03_evBoxOk 4 ⟨5305, 5313, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_470 :
    m9t06_03_evBoxOk 4 ⟨5313, 5321, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_471 :
    m9t06_03_evBoxOk 4 ⟨5321, 5329, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_472 :
    m9t06_03_evBoxOk 4 ⟨5329, 5337, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_473 :
    m9t06_03_evBoxOk 4 ⟨5337, 5345, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_474 :
    m9t06_03_evBoxOk 4 ⟨5345, 5353, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_475 :
    m9t06_03_evBoxOk 4 ⟨5353, 5361, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_476 :
    m9t06_03_evBoxOk 4 ⟨5361, 5369, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_477 :
    m9t06_03_evBoxOk 4 ⟨5369, 5377, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_478 :
    m9t06_03_evBoxOk 4 ⟨5377, 5385, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_479 :
    m9t06_03_evBoxOk 4 ⟨5385, 5393, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_480 :
    m9t06_03_evBoxOk 4 ⟨5393, 5401, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_481 :
    m9t06_03_evBoxOk 4 ⟨5401, 5409, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_482 :
    m9t06_03_evBoxOk 4 ⟨5409, 5417, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_483 :
    m9t06_03_evBoxOk 4 ⟨5417, 5425, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_484 :
    m9t06_03_evBoxOk 4 ⟨5425, 5433, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_485 :
    m9t06_03_evBoxOk 4 ⟨5433, 5441, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_486 :
    m9t06_03_evBoxOk 4 ⟨5441, 5449, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_487 :
    m9t06_03_evBoxOk 4 ⟨5449, 5457, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_488 :
    m9t06_03_evBoxOk 4 ⟨5457, 5465, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_489 :
    m9t06_03_evBoxOk 4 ⟨5465, 5473, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_490 :
    m9t06_03_evBoxOk 4 ⟨5473, 5481, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_491 :
    m9t06_03_evBoxOk 4 ⟨5481, 5489, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_492 :
    m9t06_03_evBoxOk 4 ⟨5489, 5497, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_493 :
    m9t06_03_evBoxOk 4 ⟨5497, 5505, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_494 :
    m9t06_03_evBoxOk 4 ⟨5505, 5513, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_495 :
    m9t06_03_evBoxOk 4 ⟨5513, 5521, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_496 :
    m9t06_03_evBoxOk 4 ⟨5521, 5529, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_497 :
    m9t06_03_evBoxOk 4 ⟨5529, 5537, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_498 :
    m9t06_03_evBoxOk 4 ⟨5537, 5545, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_499 :
    m9t06_03_evBoxOk 4 ⟨5545, 5553, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_500 :
    m9t06_03_evBoxOk 4 ⟨5553, 5561, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_501 :
    m9t06_03_evBoxOk 4 ⟨5561, 5569, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_502 :
    m9t06_03_evBoxOk 4 ⟨5569, 5577, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_503 :
    m9t06_03_evBoxOk 4 ⟨5577, 5585, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_504 :
    m9t06_03_evBoxOk 4 ⟨5585, 5593, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_505 :
    m9t06_03_evBoxOk 4 ⟨5593, 5601, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_506 :
    m9t06_03_evBoxOk 4 ⟨5601, 5609, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_507 :
    m9t06_03_evBoxOk 4 ⟨5609, 5617, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_508 :
    m9t06_03_evBoxOk 4 ⟨5617, 5633, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_509 :
    m9t06_03_evBoxOk 4 ⟨5633, 5649, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_510 :
    m9t06_03_evBoxOk 4 ⟨5649, 5665, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_511 :
    m9t06_03_evBoxOk 4 ⟨5665, 5681, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_512 :
    m9t06_03_evBoxOk 4 ⟨5681, 5697, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_513 :
    m9t06_03_evBoxOk 4 ⟨5697, 5713, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_514 :
    m9t06_03_evBoxOk 4 ⟨5713, 5729, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_515 :
    m9t06_03_evBoxOk 4 ⟨5729, 5745, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_516 :
    m9t06_03_evBoxOk 4 ⟨5745, 5761, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_517 :
    m9t06_03_evBoxOk 4 ⟨5761, 5777, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_518 :
    m9t06_03_evBoxOk 4 ⟨5777, 5793, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_519 :
    m9t06_03_evBoxOk 4 ⟨5793, 5809, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_520 :
    m9t06_03_evBoxOk 4 ⟨5809, 5825, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_521 :
    m9t06_03_evBoxOk 4 ⟨5825, 5841, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_522 :
    m9t06_03_evBoxOk 4 ⟨5841, 5857, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_523 :
    m9t06_03_evBoxOk 4 ⟨5857, 5873, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_524 :
    m9t06_03_evBoxOk 4 ⟨5873, 5889, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_525 :
    m9t06_03_evBoxOk 4 ⟨5889, 5905, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_526 :
    m9t06_03_evBoxOk 4 ⟨5905, 5921, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_527 :
    m9t06_03_evBoxOk 4 ⟨5921, 5937, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_528 :
    m9t06_03_evBoxOk 4 ⟨5937, 5953, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_529 :
    m9t06_03_evBoxOk 4 ⟨5953, 5969, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_530 :
    m9t06_03_evBoxOk 4 ⟨5969, 5985, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_531 :
    m9t06_03_evBoxOk 4 ⟨5985, 6001, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_532 :
    m9t06_03_evBoxOk 4 ⟨6001, 6017, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_533 :
    m9t06_03_evBoxOk 4 ⟨6017, 6033, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_534 :
    m9t06_03_evBoxOk 4 ⟨6033, 6049, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_535 :
    m9t06_03_evBoxOk 4 ⟨6049, 6065, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_536 :
    m9t06_03_evBoxOk 4 ⟨6065, 6081, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_537 :
    m9t06_03_evBoxOk 4 ⟨6081, 6097, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_538 :
    m9t06_03_evBoxOk 4 ⟨6097, 6113, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_539 :
    m9t06_03_evBoxOk 4 ⟨6113, 6129, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_540 :
    m9t06_03_evBoxOk 4 ⟨6129, 6161, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_541 :
    m9t06_03_evBoxOk 4 ⟨6161, 6193, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_542 :
    m9t06_03_evBoxOk 4 ⟨6193, 6225, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_543 :
    m9t06_03_evBoxOk 4 ⟨6225, 6257, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_544 :
    m9t06_03_evBoxOk 4 ⟨6257, 6289, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_545 :
    m9t06_03_evBoxOk 4 ⟨6289, 6321, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_546 :
    m9t06_03_evBoxOk 4 ⟨6321, 6353, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_547 :
    m9t06_03_evBoxOk 4 ⟨6353, 6385, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_548 :
    m9t06_03_evBoxOk 4 ⟨6385, 6417, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_549 :
    m9t06_03_evBoxOk 4 ⟨6417, 6449, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_550 :
    m9t06_03_evBoxOk 4 ⟨6449, 6481, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_551 :
    m9t06_03_evBoxOk 4 ⟨6481, 6513, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_552 :
    m9t06_03_evBoxOk 4 ⟨6513, 6545, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_553 :
    m9t06_03_evBoxOk 4 ⟨6545, 6577, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_554 :
    m9t06_03_evBoxOk 4 ⟨6577, 6609, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_555 :
    m9t06_03_evBoxOk 4 ⟨6609, 6641, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_556 :
    m9t06_03_evBoxOk 4 ⟨6641, 6673, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_557 :
    m9t06_03_evBoxOk 4 ⟨6673, 6705, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_558 :
    m9t06_03_evBoxOk 4 ⟨6705, 6737, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_559 :
    m9t06_03_evBoxOk 4 ⟨6737, 6769, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_560 :
    m9t06_03_evBoxOk 4 ⟨6769, 6801, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_561 :
    m9t06_03_evBoxOk 4 ⟨6801, 6833, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_562 :
    m9t06_03_evBoxOk 4 ⟨6833, 6865, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_563 :
    m9t06_03_evBoxOk 4 ⟨6865, 6897, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_564 :
    m9t06_03_evBoxOk 4 ⟨6897, 6961, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_565 :
    m9t06_03_evBoxOk 4 ⟨6961, 7025, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_566 :
    m9t06_03_evBoxOk 4 ⟨7025, 7089, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_567 :
    m9t06_03_evBoxOk 4 ⟨7089, 7153, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_568 :
    m9t06_03_evBoxOk 4 ⟨7153, 7217, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_569 :
    m9t06_03_evBoxOk 4 ⟨7217, 7281, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_570 :
    m9t06_03_evBoxOk 4 ⟨7281, 7345, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_571 :
    m9t06_03_evBoxOk 4 ⟨7345, 7409, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_572 :
    m9t06_03_evBoxOk 4 ⟨7409, 7473, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_573 :
    m9t06_03_evBoxOk 4 ⟨7473, 7537, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_574 :
    m9t06_03_evBoxOk 4 ⟨7537, 7601, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_575 :
    m9t06_03_evBoxOk 4 ⟨7601, 7665, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_576 :
    m9t06_03_evBoxOk 4 ⟨7665, 7729, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_577 :
    m9t06_03_evBoxOk 4 ⟨7729, 7793, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_578 :
    m9t06_03_evBoxOk 4 ⟨7793, 7857, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_579 :
    m9t06_03_evBoxOk 4 ⟨7857, 7921, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_580 :
    m9t06_03_evBoxOk 4 ⟨7921, 7985, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_581 :
    m9t06_03_evBoxOk 4 ⟨7985, 8049, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_582 :
    m9t06_03_evBoxOk 4 ⟨8049, 8113, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_583 :
    m9t06_03_evBoxOk 4 ⟨8113, 8177, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_584 :
    m9t06_03_evBoxOk 4 ⟨8177, 8305, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_585 :
    m9t06_03_evBoxOk 4 ⟨8305, 8433, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_586 :
    m9t06_03_evBoxOk 4 ⟨8433, 8561, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_587 :
    m9t06_03_evBoxOk 4 ⟨8561, 8689, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_588 :
    m9t06_03_evBoxOk 4 ⟨8689, 8817, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_589 :
    m9t06_03_evBoxOk 4 ⟨8817, 8945, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_590 :
    m9t06_03_evBoxOk 4 ⟨8945, 9073, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_591 :
    m9t06_03_evBoxOk 4 ⟨9073, 9201, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_592 :
    m9t06_03_evBoxOk 4 ⟨9201, 9329, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_593 :
    m9t06_03_evBoxOk 4 ⟨9329, 9457, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_594 :
    m9t06_03_evBoxOk 4 ⟨9457, 9585, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_595 :
    m9t06_03_evBoxOk 4 ⟨9585, 9713, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_596 :
    m9t06_03_evBoxOk 4 ⟨9713, 9841, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_597 :
    m9t06_03_evBoxOk 4 ⟨9841, 9969, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_598 :
    m9t06_03_evBoxOk 4 ⟨9969, 10097, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_599 :
    m9t06_03_evBoxOk 4 ⟨10097, 10225, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_600 :
    m9t06_03_evBoxOk 4 ⟨10225, 10353, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_601 :
    m9t06_03_evBoxOk 4 ⟨10353, 10609, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_602 :
    m9t06_03_evBoxOk 4 ⟨10609, 10865, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_603 :
    m9t06_03_evBoxOk 4 ⟨10865, 11121, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_604 :
    m9t06_03_evBoxOk 4 ⟨11121, 11377, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_605 :
    m9t06_03_evBoxOk 4 ⟨11377, 11633, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_606 :
    m9t06_03_evBoxOk 4 ⟨11633, 11889, 512, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_607 :
    m9t06_03_evBoxOk 4 ⟨11889, 12145, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_608 :
    m9t06_03_evBoxOk 4 ⟨12145, 12401, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_609 :
    m9t06_03_evBoxOk 4 ⟨12401, 12657, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_610 :
    m9t06_03_evBoxOk 4 ⟨12657, 12913, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_611 :
    m9t06_03_evBoxOk 4 ⟨12913, 13169, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_612 :
    m9t06_03_evBoxOk 4 ⟨13169, 13425, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_613 :
    m9t06_03_evBoxOk 4 ⟨13425, 13681, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_614 :
    m9t06_03_evBoxOk 4 ⟨13681, 13937, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_615 :
    m9t06_03_evBoxOk 4 ⟨13937, 14193, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_616 :
    m9t06_03_evBoxOk 4 ⟨14193, 14705, 512, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_617 :
    m9t06_03_evBoxOk 4 ⟨14705, 15217, 512, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_618 :
    m9t06_03_evBoxOk 4 ⟨15217, 15729, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_619 :
    m9t06_03_evBoxOk 4 ⟨15729, 16241, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_620 :
    m9t06_03_evBoxOk 4 ⟨16241, 16753, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_621 :
    m9t06_03_evBoxOk 4 ⟨16753, 17265, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_622 :
    m9t06_03_evBoxOk 4 ⟨17265, 17777, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_623 :
    m9t06_03_evBoxOk 4 ⟨17777, 18289, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_624 :
    m9t06_03_evBoxOk 4 ⟨18289, 18801, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_625 :
    m9t06_03_evBoxOk 4 ⟨18801, 19313, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_626 :
    m9t06_03_evBoxOk 4 ⟨19313, 19825, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_627 :
    m9t06_03_evBoxOk 4 ⟨19825, 20337, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_628 :
    m9t06_03_evBoxOk 4 ⟨20337, 20849, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_629 :
    m9t06_03_evBoxOk 4 ⟨20849, 21361, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_630 :
    m9t06_03_evBoxOk 4 ⟨21361, 21873, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_631 :
    m9t06_03_evBoxOk 4 ⟨21873, 22385, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_632 :
    m9t06_03_evBoxOk 4 ⟨22385, 22897, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_633 :
    m9t06_03_evBoxOk 4 ⟨22897, 23921, 512, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_634 :
    m9t06_03_evBoxOk 4 ⟨23921, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06_03_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      2735 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      5 1 (m9t06_03_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_59 <|
  hr
private theorem m9t06_03_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      3049 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      2735 512 (m9t06_03_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_119 <|
  hr
private theorem m9t06_03_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      3529 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      3049 512 (m9t06_03_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_179 <|
  hr
private theorem m9t06_03_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      3805 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      3529 512 (m9t06_03_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_239 <|
  hr
private theorem m9t06_03_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      4045 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      3805 512 (m9t06_03_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_299 <|
  hr
private theorem m9t06_03_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      4433 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      4045 512 (m9t06_03_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_359 <|
  hr
private theorem m9t06_03_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      4913 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      4433 512 (m9t06_03_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_419 <|
  hr
private theorem m9t06_03_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      5393 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      4913 512 (m9t06_03_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_479 <|
  hr
private theorem m9t06_03_ev4_ok_s8 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      6129 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      5393 512 (m9t06_03_ev4_boxes_c8 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_521 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_522 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_523 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_524 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_525 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_526 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_527 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_528 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_529 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_530 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_531 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_532 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_533 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_534 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_535 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_536 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_537 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_538 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_539 <|
  hr
private theorem m9t06_03_ev4_ok_s9 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      10225 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      6129 512 (m9t06_03_ev4_boxes_c9 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_540 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_541 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_542 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_543 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_544 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_545 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_546 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_547 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_548 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_549 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_550 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_551 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_552 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_553 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_554 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_555 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_556 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_557 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_558 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_559 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_560 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_561 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_562 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_563 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_564 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_565 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_566 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_567 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_568 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_569 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_570 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_571 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_572 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_573 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_574 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_575 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_576 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_577 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_578 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_579 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_580 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_581 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_582 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_583 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_584 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_585 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_586 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_587 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_588 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_589 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_590 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_591 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_592 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_593 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_594 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_595 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_596 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_597 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_598 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_599 <|
  hr
private theorem m9t06_03_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      10225 512 m9t06_03_ev4_boxes_c10 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_600 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_601 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_602 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_603 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_604 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_605 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_606 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_607 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_608 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_609 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_610 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_611 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_612 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_613 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_614 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_615 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_616 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_617 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_618 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_619 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_620 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_621 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_622 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_623 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_624 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_625 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_626 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_627 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_628 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_629 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_630 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_631 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_632 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_633 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06_03_ev4_634 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t06_03_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_03_m11 m9t06_03_m12 m9t06_03_m22
      m9t06_03_m11Col m9t06_03_m12Col m9t06_03_m22Col
      m9t06_03_hsI m9t06_03_hσI m9t06_03_heI
      4 48 1
      5 1 m9t06_03_ev4_boxes = true :=
  m9t06_03_ev4_ok_s0 <|
  m9t06_03_ev4_ok_s1 <|
  m9t06_03_ev4_ok_s2 <|
  m9t06_03_ev4_ok_s3 <|
  m9t06_03_ev4_ok_s4 <|
  m9t06_03_ev4_ok_s5 <|
  m9t06_03_ev4_ok_s6 <|
  m9t06_03_ev4_ok_s7 <|
  m9t06_03_ev4_ok_s8 <|
  m9t06_03_ev4_ok_s9 <|
  m9t06_03_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
