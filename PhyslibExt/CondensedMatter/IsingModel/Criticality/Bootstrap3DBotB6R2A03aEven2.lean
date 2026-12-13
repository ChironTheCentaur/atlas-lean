/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03aCore

/-!
# Mixed Even Chunk 2 for `[0.51735,0.517525]x[1.398,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6r2a_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_03a_ev4_0 :
    b6r2a_03a_evBoxOk 4 ⟨2560, 2561, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_1 :
    b6r2a_03a_evBoxOk 4 ⟨2561, 2563, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_2 :
    b6r2a_03a_evBoxOk 4 ⟨2563, 2565, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_3 :
    b6r2a_03a_evBoxOk 4 ⟨2565, 2567, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_4 :
    b6r2a_03a_evBoxOk 4 ⟨2567, 2569, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_5 :
    b6r2a_03a_evBoxOk 4 ⟨2569, 2571, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_6 :
    b6r2a_03a_evBoxOk 4 ⟨2571, 2573, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_7 :
    b6r2a_03a_evBoxOk 4 ⟨2573, 2575, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_8 :
    b6r2a_03a_evBoxOk 4 ⟨2575, 2577, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_9 :
    b6r2a_03a_evBoxOk 4 ⟨2577, 2579, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_10 :
    b6r2a_03a_evBoxOk 4 ⟨2579, 2581, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_11 :
    b6r2a_03a_evBoxOk 4 ⟨2581, 2583, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_12 :
    b6r2a_03a_evBoxOk 4 ⟨2583, 2585, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_13 :
    b6r2a_03a_evBoxOk 4 ⟨2585, 2587, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_14 :
    b6r2a_03a_evBoxOk 4 ⟨2587, 2589, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_15 :
    b6r2a_03a_evBoxOk 4 ⟨2589, 2591, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_16 :
    b6r2a_03a_evBoxOk 4 ⟨2591, 2593, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_17 :
    b6r2a_03a_evBoxOk 4 ⟨2593, 2595, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_18 :
    b6r2a_03a_evBoxOk 4 ⟨2595, 2597, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_19 :
    b6r2a_03a_evBoxOk 4 ⟨2597, 2599, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_20 :
    b6r2a_03a_evBoxOk 4 ⟨2599, 2601, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_21 :
    b6r2a_03a_evBoxOk 4 ⟨2601, 2603, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_22 :
    b6r2a_03a_evBoxOk 4 ⟨2603, 2605, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_23 :
    b6r2a_03a_evBoxOk 4 ⟨2605, 2607, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_24 :
    b6r2a_03a_evBoxOk 4 ⟨2607, 2609, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_25 :
    b6r2a_03a_evBoxOk 4 ⟨2609, 2613, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_26 :
    b6r2a_03a_evBoxOk 4 ⟨2613, 2617, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_27 :
    b6r2a_03a_evBoxOk 4 ⟨2617, 2621, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_28 :
    b6r2a_03a_evBoxOk 4 ⟨2621, 2625, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_29 :
    b6r2a_03a_evBoxOk 4 ⟨2625, 2629, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_30 :
    b6r2a_03a_evBoxOk 4 ⟨2629, 2633, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_31 :
    b6r2a_03a_evBoxOk 4 ⟨2633, 2637, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_32 :
    b6r2a_03a_evBoxOk 4 ⟨2637, 2641, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_33 :
    b6r2a_03a_evBoxOk 4 ⟨2641, 2645, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_34 :
    b6r2a_03a_evBoxOk 4 ⟨2645, 2649, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_35 :
    b6r2a_03a_evBoxOk 4 ⟨2649, 2653, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_36 :
    b6r2a_03a_evBoxOk 4 ⟨2653, 2657, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_37 :
    b6r2a_03a_evBoxOk 4 ⟨2657, 2661, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_38 :
    b6r2a_03a_evBoxOk 4 ⟨2661, 2665, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_39 :
    b6r2a_03a_evBoxOk 4 ⟨2665, 2669, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_40 :
    b6r2a_03a_evBoxOk 4 ⟨2669, 2673, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_41 :
    b6r2a_03a_evBoxOk 4 ⟨2673, 2677, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_42 :
    b6r2a_03a_evBoxOk 4 ⟨2677, 2681, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_43 :
    b6r2a_03a_evBoxOk 4 ⟨2681, 2685, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_44 :
    b6r2a_03a_evBoxOk 4 ⟨2685, 2689, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_45 :
    b6r2a_03a_evBoxOk 4 ⟨2689, 2693, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_46 :
    b6r2a_03a_evBoxOk 4 ⟨2693, 2697, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_47 :
    b6r2a_03a_evBoxOk 4 ⟨2697, 2701, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_48 :
    b6r2a_03a_evBoxOk 4 ⟨2701, 2705, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_49 :
    b6r2a_03a_evBoxOk 4 ⟨2705, 2709, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_50 :
    b6r2a_03a_evBoxOk 4 ⟨2709, 2713, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_51 :
    b6r2a_03a_evBoxOk 4 ⟨2713, 2717, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_52 :
    b6r2a_03a_evBoxOk 4 ⟨2717, 2721, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_53 :
    b6r2a_03a_evBoxOk 4 ⟨2721, 2723, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_54 :
    b6r2a_03a_evBoxOk 4 ⟨2723, 2725, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_55 :
    b6r2a_03a_evBoxOk 4 ⟨2725, 2727, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_56 :
    b6r2a_03a_evBoxOk 4 ⟨2727, 2729, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_57 :
    b6r2a_03a_evBoxOk 4 ⟨2729, 2731, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_58 :
    b6r2a_03a_evBoxOk 4 ⟨2731, 2733, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_59 :
    b6r2a_03a_evBoxOk 4 ⟨2733, 2735, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_60 :
    b6r2a_03a_evBoxOk 4 ⟨2735, 2737, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_61 :
    b6r2a_03a_evBoxOk 4 ⟨2737, 2739, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_62 :
    b6r2a_03a_evBoxOk 4 ⟨2739, 2741, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_63 :
    b6r2a_03a_evBoxOk 4 ⟨2741, 2743, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_64 :
    b6r2a_03a_evBoxOk 4 ⟨2743, 2745, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_65 :
    b6r2a_03a_evBoxOk 4 ⟨2745, 2747, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_66 :
    b6r2a_03a_evBoxOk 4 ⟨2747, 2749, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_67 :
    b6r2a_03a_evBoxOk 4 ⟨2749, 2751, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_68 :
    b6r2a_03a_evBoxOk 4 ⟨2751, 2753, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_69 :
    b6r2a_03a_evBoxOk 4 ⟨2753, 2755, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_70 :
    b6r2a_03a_evBoxOk 4 ⟨2755, 2757, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_71 :
    b6r2a_03a_evBoxOk 4 ⟨2757, 2759, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_72 :
    b6r2a_03a_evBoxOk 4 ⟨2759, 2761, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_73 :
    b6r2a_03a_evBoxOk 4 ⟨2761, 2763, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_74 :
    b6r2a_03a_evBoxOk 4 ⟨2763, 2765, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_75 :
    b6r2a_03a_evBoxOk 4 ⟨2765, 2767, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_76 :
    b6r2a_03a_evBoxOk 4 ⟨2767, 2769, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_77 :
    b6r2a_03a_evBoxOk 4 ⟨2769, 2773, 512, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_78 :
    b6r2a_03a_evBoxOk 4 ⟨2773, 2777, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_79 :
    b6r2a_03a_evBoxOk 4 ⟨2777, 2781, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_80 :
    b6r2a_03a_evBoxOk 4 ⟨2781, 2785, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_81 :
    b6r2a_03a_evBoxOk 4 ⟨2785, 2789, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_82 :
    b6r2a_03a_evBoxOk 4 ⟨2789, 2793, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_83 :
    b6r2a_03a_evBoxOk 4 ⟨2793, 2797, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_84 :
    b6r2a_03a_evBoxOk 4 ⟨2797, 2801, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_85 :
    b6r2a_03a_evBoxOk 4 ⟨2801, 2805, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_86 :
    b6r2a_03a_evBoxOk 4 ⟨2805, 2809, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_87 :
    b6r2a_03a_evBoxOk 4 ⟨2809, 2813, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_88 :
    b6r2a_03a_evBoxOk 4 ⟨2813, 2817, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_89 :
    b6r2a_03a_evBoxOk 4 ⟨2817, 2821, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_90 :
    b6r2a_03a_evBoxOk 4 ⟨2821, 2825, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_91 :
    b6r2a_03a_evBoxOk 4 ⟨2825, 2833, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_92 :
    b6r2a_03a_evBoxOk 4 ⟨2833, 2841, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_93 :
    b6r2a_03a_evBoxOk 4 ⟨2841, 2849, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_94 :
    b6r2a_03a_evBoxOk 4 ⟨2849, 2857, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_95 :
    b6r2a_03a_evBoxOk 4 ⟨2857, 2865, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_96 :
    b6r2a_03a_evBoxOk 4 ⟨2865, 2873, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_97 :
    b6r2a_03a_evBoxOk 4 ⟨2873, 2881, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_98 :
    b6r2a_03a_evBoxOk 4 ⟨2881, 2889, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_99 :
    b6r2a_03a_evBoxOk 4 ⟨2889, 2897, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_100 :
    b6r2a_03a_evBoxOk 4 ⟨2897, 2905, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_101 :
    b6r2a_03a_evBoxOk 4 ⟨2905, 2913, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_102 :
    b6r2a_03a_evBoxOk 4 ⟨2913, 2921, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_103 :
    b6r2a_03a_evBoxOk 4 ⟨2921, 2929, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_104 :
    b6r2a_03a_evBoxOk 4 ⟨2929, 2937, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_105 :
    b6r2a_03a_evBoxOk 4 ⟨2937, 2945, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_106 :
    b6r2a_03a_evBoxOk 4 ⟨2945, 2953, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_107 :
    b6r2a_03a_evBoxOk 4 ⟨2953, 2961, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_108 :
    b6r2a_03a_evBoxOk 4 ⟨2961, 2969, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_109 :
    b6r2a_03a_evBoxOk 4 ⟨2969, 2977, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_110 :
    b6r2a_03a_evBoxOk 4 ⟨2977, 2985, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_111 :
    b6r2a_03a_evBoxOk 4 ⟨2985, 2993, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_112 :
    b6r2a_03a_evBoxOk 4 ⟨2993, 3001, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_113 :
    b6r2a_03a_evBoxOk 4 ⟨3001, 3009, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_114 :
    b6r2a_03a_evBoxOk 4 ⟨3009, 3017, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_115 :
    b6r2a_03a_evBoxOk 4 ⟨3017, 3033, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_116 :
    b6r2a_03a_evBoxOk 4 ⟨3033, 3049, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_117 :
    b6r2a_03a_evBoxOk 4 ⟨3049, 3065, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_118 :
    b6r2a_03a_evBoxOk 4 ⟨3065, 3081, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_119 :
    b6r2a_03a_evBoxOk 4 ⟨3081, 3097, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_120 :
    b6r2a_03a_evBoxOk 4 ⟨3097, 3113, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_121 :
    b6r2a_03a_evBoxOk 4 ⟨3113, 3129, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_122 :
    b6r2a_03a_evBoxOk 4 ⟨3129, 3145, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_123 :
    b6r2a_03a_evBoxOk 4 ⟨3145, 3161, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_124 :
    b6r2a_03a_evBoxOk 4 ⟨3161, 3177, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_125 :
    b6r2a_03a_evBoxOk 4 ⟨3177, 3193, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_126 :
    b6r2a_03a_evBoxOk 4 ⟨3193, 3209, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_127 :
    b6r2a_03a_evBoxOk 4 ⟨3209, 3225, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_128 :
    b6r2a_03a_evBoxOk 4 ⟨3225, 3241, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_129 :
    b6r2a_03a_evBoxOk 4 ⟨3241, 3257, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_130 :
    b6r2a_03a_evBoxOk 4 ⟨3257, 3273, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_131 :
    b6r2a_03a_evBoxOk 4 ⟨3273, 3289, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_132 :
    b6r2a_03a_evBoxOk 4 ⟨3289, 3305, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_133 :
    b6r2a_03a_evBoxOk 4 ⟨3305, 3321, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_134 :
    b6r2a_03a_evBoxOk 4 ⟨3321, 3337, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_135 :
    b6r2a_03a_evBoxOk 4 ⟨3337, 3353, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_136 :
    b6r2a_03a_evBoxOk 4 ⟨3353, 3369, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_137 :
    b6r2a_03a_evBoxOk 4 ⟨3369, 3385, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_138 :
    b6r2a_03a_evBoxOk 4 ⟨3385, 3401, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_139 :
    b6r2a_03a_evBoxOk 4 ⟨3401, 3417, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_140 :
    b6r2a_03a_evBoxOk 4 ⟨3417, 3433, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_141 :
    b6r2a_03a_evBoxOk 4 ⟨3433, 3449, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_142 :
    b6r2a_03a_evBoxOk 4 ⟨3449, 3465, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_143 :
    b6r2a_03a_evBoxOk 4 ⟨3465, 3481, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_144 :
    b6r2a_03a_evBoxOk 4 ⟨3481, 3497, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_145 :
    b6r2a_03a_evBoxOk 4 ⟨3497, 3505, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_146 :
    b6r2a_03a_evBoxOk 4 ⟨3505, 3513, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_147 :
    b6r2a_03a_evBoxOk 4 ⟨3513, 3521, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_148 :
    b6r2a_03a_evBoxOk 4 ⟨3521, 3529, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_149 :
    b6r2a_03a_evBoxOk 4 ⟨3529, 3537, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_150 :
    b6r2a_03a_evBoxOk 4 ⟨3537, 3545, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_151 :
    b6r2a_03a_evBoxOk 4 ⟨3545, 3553, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_152 :
    b6r2a_03a_evBoxOk 4 ⟨3553, 3561, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_153 :
    b6r2a_03a_evBoxOk 4 ⟨3561, 3569, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_154 :
    b6r2a_03a_evBoxOk 4 ⟨3569, 3577, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_155 :
    b6r2a_03a_evBoxOk 4 ⟨3577, 3585, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_156 :
    b6r2a_03a_evBoxOk 4 ⟨3585, 3593, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_157 :
    b6r2a_03a_evBoxOk 4 ⟨3593, 3601, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_158 :
    b6r2a_03a_evBoxOk 4 ⟨3601, 3609, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_159 :
    b6r2a_03a_evBoxOk 4 ⟨3609, 3617, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_160 :
    b6r2a_03a_evBoxOk 4 ⟨3617, 3625, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_161 :
    b6r2a_03a_evBoxOk 4 ⟨3625, 3633, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_162 :
    b6r2a_03a_evBoxOk 4 ⟨3633, 3641, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_163 :
    b6r2a_03a_evBoxOk 4 ⟨3641, 3649, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_164 :
    b6r2a_03a_evBoxOk 4 ⟨3649, 3657, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_165 :
    b6r2a_03a_evBoxOk 4 ⟨3657, 3665, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_166 :
    b6r2a_03a_evBoxOk 4 ⟨3665, 3673, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_167 :
    b6r2a_03a_evBoxOk 4 ⟨3673, 3681, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_168 :
    b6r2a_03a_evBoxOk 4 ⟨3681, 3689, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_169 :
    b6r2a_03a_evBoxOk 4 ⟨3689, 3693, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_170 :
    b6r2a_03a_evBoxOk 4 ⟨3693, 3697, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_171 :
    b6r2a_03a_evBoxOk 4 ⟨3697, 3701, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_172 :
    b6r2a_03a_evBoxOk 4 ⟨3701, 3705, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_173 :
    b6r2a_03a_evBoxOk 4 ⟨3705, 3709, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_174 :
    b6r2a_03a_evBoxOk 4 ⟨3709, 3713, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_175 :
    b6r2a_03a_evBoxOk 4 ⟨3713, 3717, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_176 :
    b6r2a_03a_evBoxOk 4 ⟨3717, 3721, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_177 :
    b6r2a_03a_evBoxOk 4 ⟨3721, 3725, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_178 :
    b6r2a_03a_evBoxOk 4 ⟨3725, 3729, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_179 :
    b6r2a_03a_evBoxOk 4 ⟨3729, 3733, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_180 :
    b6r2a_03a_evBoxOk 4 ⟨3733, 3737, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_181 :
    b6r2a_03a_evBoxOk 4 ⟨3737, 3741, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_182 :
    b6r2a_03a_evBoxOk 4 ⟨3741, 3745, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_183 :
    b6r2a_03a_evBoxOk 4 ⟨3745, 3749, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_184 :
    b6r2a_03a_evBoxOk 4 ⟨3749, 3753, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_185 :
    b6r2a_03a_evBoxOk 4 ⟨3753, 3757, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_186 :
    b6r2a_03a_evBoxOk 4 ⟨3757, 3761, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_187 :
    b6r2a_03a_evBoxOk 4 ⟨3761, 3765, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_188 :
    b6r2a_03a_evBoxOk 4 ⟨3765, 3769, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_189 :
    b6r2a_03a_evBoxOk 4 ⟨3769, 3773, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_190 :
    b6r2a_03a_evBoxOk 4 ⟨3773, 3777, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_191 :
    b6r2a_03a_evBoxOk 4 ⟨3777, 3781, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_192 :
    b6r2a_03a_evBoxOk 4 ⟨3781, 3785, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_193 :
    b6r2a_03a_evBoxOk 4 ⟨3785, 3789, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_194 :
    b6r2a_03a_evBoxOk 4 ⟨3789, 3793, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_195 :
    b6r2a_03a_evBoxOk 4 ⟨3793, 3797, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_196 :
    b6r2a_03a_evBoxOk 4 ⟨3797, 3801, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_197 :
    b6r2a_03a_evBoxOk 4 ⟨3801, 3805, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_198 :
    b6r2a_03a_evBoxOk 4 ⟨3805, 3809, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_199 :
    b6r2a_03a_evBoxOk 4 ⟨3809, 3813, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_200 :
    b6r2a_03a_evBoxOk 4 ⟨3813, 3817, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_201 :
    b6r2a_03a_evBoxOk 4 ⟨3817, 3821, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_202 :
    b6r2a_03a_evBoxOk 4 ⟨3821, 3825, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_203 :
    b6r2a_03a_evBoxOk 4 ⟨3825, 3829, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_204 :
    b6r2a_03a_evBoxOk 4 ⟨3829, 3833, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_205 :
    b6r2a_03a_evBoxOk 4 ⟨3833, 3837, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_206 :
    b6r2a_03a_evBoxOk 4 ⟨3837, 3841, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_207 :
    b6r2a_03a_evBoxOk 4 ⟨3841, 3845, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_208 :
    b6r2a_03a_evBoxOk 4 ⟨3845, 3849, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_209 :
    b6r2a_03a_evBoxOk 4 ⟨3849, 3853, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_210 :
    b6r2a_03a_evBoxOk 4 ⟨3853, 3857, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_211 :
    b6r2a_03a_evBoxOk 4 ⟨3857, 3861, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_212 :
    b6r2a_03a_evBoxOk 4 ⟨3861, 3865, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_213 :
    b6r2a_03a_evBoxOk 4 ⟨3865, 3869, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_214 :
    b6r2a_03a_evBoxOk 4 ⟨3869, 3873, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_215 :
    b6r2a_03a_evBoxOk 4 ⟨3873, 3877, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_216 :
    b6r2a_03a_evBoxOk 4 ⟨3877, 3881, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_217 :
    b6r2a_03a_evBoxOk 4 ⟨3881, 3885, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_218 :
    b6r2a_03a_evBoxOk 4 ⟨3885, 3889, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_219 :
    b6r2a_03a_evBoxOk 4 ⟨3889, 3893, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_220 :
    b6r2a_03a_evBoxOk 4 ⟨3893, 3897, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_221 :
    b6r2a_03a_evBoxOk 4 ⟨3897, 3901, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_222 :
    b6r2a_03a_evBoxOk 4 ⟨3901, 3905, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_223 :
    b6r2a_03a_evBoxOk 4 ⟨3905, 3909, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_224 :
    b6r2a_03a_evBoxOk 4 ⟨3909, 3913, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_225 :
    b6r2a_03a_evBoxOk 4 ⟨3913, 3917, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_226 :
    b6r2a_03a_evBoxOk 4 ⟨3917, 3921, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_227 :
    b6r2a_03a_evBoxOk 4 ⟨3921, 3925, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_228 :
    b6r2a_03a_evBoxOk 4 ⟨3925, 3929, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_229 :
    b6r2a_03a_evBoxOk 4 ⟨3929, 3933, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_230 :
    b6r2a_03a_evBoxOk 4 ⟨3933, 3937, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_231 :
    b6r2a_03a_evBoxOk 4 ⟨3937, 3941, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_232 :
    b6r2a_03a_evBoxOk 4 ⟨3941, 3945, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_233 :
    b6r2a_03a_evBoxOk 4 ⟨3945, 3949, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_234 :
    b6r2a_03a_evBoxOk 4 ⟨3949, 3953, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_235 :
    b6r2a_03a_evBoxOk 4 ⟨3953, 3957, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_236 :
    b6r2a_03a_evBoxOk 4 ⟨3957, 3961, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_237 :
    b6r2a_03a_evBoxOk 4 ⟨3961, 3965, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_238 :
    b6r2a_03a_evBoxOk 4 ⟨3965, 3969, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_239 :
    b6r2a_03a_evBoxOk 4 ⟨3969, 3973, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_240 :
    b6r2a_03a_evBoxOk 4 ⟨3973, 3977, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_241 :
    b6r2a_03a_evBoxOk 4 ⟨3977, 3981, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_242 :
    b6r2a_03a_evBoxOk 4 ⟨3981, 3985, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_243 :
    b6r2a_03a_evBoxOk 4 ⟨3985, 3989, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_244 :
    b6r2a_03a_evBoxOk 4 ⟨3989, 3993, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_245 :
    b6r2a_03a_evBoxOk 4 ⟨3993, 3997, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_246 :
    b6r2a_03a_evBoxOk 4 ⟨3997, 4001, 512, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_247 :
    b6r2a_03a_evBoxOk 4 ⟨4001, 4005, 512, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_248 :
    b6r2a_03a_evBoxOk 4 ⟨4005, 4009, 512, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_249 :
    b6r2a_03a_evBoxOk 4 ⟨4009, 4013, 512, 21, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_250 :
    b6r2a_03a_evBoxOk 4 ⟨4013, 4015, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_251 :
    b6r2a_03a_evBoxOk 4 ⟨4015, 4017, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_252 :
    b6r2a_03a_evBoxOk 4 ⟨4017, 4019, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_253 :
    b6r2a_03a_evBoxOk 4 ⟨4019, 4021, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_254 :
    b6r2a_03a_evBoxOk 4 ⟨4021, 4023, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_255 :
    b6r2a_03a_evBoxOk 4 ⟨4023, 4025, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_256 :
    b6r2a_03a_evBoxOk 4 ⟨4025, 4027, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_257 :
    b6r2a_03a_evBoxOk 4 ⟨4027, 4029, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_258 :
    b6r2a_03a_evBoxOk 4 ⟨4029, 4031, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_259 :
    b6r2a_03a_evBoxOk 4 ⟨4031, 4033, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_260 :
    b6r2a_03a_evBoxOk 4 ⟨4033, 4035, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_261 :
    b6r2a_03a_evBoxOk 4 ⟨4035, 4037, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_262 :
    b6r2a_03a_evBoxOk 4 ⟨4037, 4039, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_263 :
    b6r2a_03a_evBoxOk 4 ⟨4039, 4041, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_264 :
    b6r2a_03a_evBoxOk 4 ⟨4041, 4043, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_265 :
    b6r2a_03a_evBoxOk 4 ⟨4043, 4045, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_266 :
    b6r2a_03a_evBoxOk 4 ⟨4045, 4047, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_267 :
    b6r2a_03a_evBoxOk 4 ⟨4047, 4049, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_268 :
    b6r2a_03a_evBoxOk 4 ⟨4049, 4051, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_269 :
    b6r2a_03a_evBoxOk 4 ⟨4051, 4053, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_270 :
    b6r2a_03a_evBoxOk 4 ⟨4053, 4055, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_271 :
    b6r2a_03a_evBoxOk 4 ⟨4055, 4057, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_272 :
    b6r2a_03a_evBoxOk 4 ⟨4057, 4059, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_273 :
    b6r2a_03a_evBoxOk 4 ⟨4059, 4061, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_274 :
    b6r2a_03a_evBoxOk 4 ⟨4061, 4063, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_275 :
    b6r2a_03a_evBoxOk 4 ⟨4063, 4065, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_276 :
    b6r2a_03a_evBoxOk 4 ⟨4065, 4067, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_277 :
    b6r2a_03a_evBoxOk 4 ⟨4067, 4069, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_278 :
    b6r2a_03a_evBoxOk 4 ⟨4069, 4071, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_279 :
    b6r2a_03a_evBoxOk 4 ⟨4071, 4073, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_280 :
    b6r2a_03a_evBoxOk 4 ⟨4073, 4075, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_281 :
    b6r2a_03a_evBoxOk 4 ⟨4075, 4077, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_282 :
    b6r2a_03a_evBoxOk 4 ⟨4077, 4079, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_283 :
    b6r2a_03a_evBoxOk 4 ⟨4079, 4081, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_284 :
    b6r2a_03a_evBoxOk 4 ⟨4081, 4083, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_285 :
    b6r2a_03a_evBoxOk 4 ⟨4083, 4085, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_286 :
    b6r2a_03a_evBoxOk 4 ⟨4085, 4087, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_287 :
    b6r2a_03a_evBoxOk 4 ⟨4087, 4089, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_288 :
    b6r2a_03a_evBoxOk 4 ⟨4089, 4091, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_289 :
    b6r2a_03a_evBoxOk 4 ⟨4091, 4093, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_290 :
    b6r2a_03a_evBoxOk 4 ⟨4093, 4095, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_291 :
    b6r2a_03a_evBoxOk 4 ⟨4095, 4097, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_292 :
    b6r2a_03a_evBoxOk 4 ⟨4097, 4099, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_293 :
    b6r2a_03a_evBoxOk 4 ⟨4099, 4101, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_294 :
    b6r2a_03a_evBoxOk 4 ⟨4101, 4103, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_295 :
    b6r2a_03a_evBoxOk 4 ⟨4103, 4105, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_296 :
    b6r2a_03a_evBoxOk 4 ⟨4105, 4107, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_297 :
    b6r2a_03a_evBoxOk 4 ⟨4107, 4109, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_298 :
    b6r2a_03a_evBoxOk 4 ⟨4109, 4111, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_299 :
    b6r2a_03a_evBoxOk 4 ⟨4111, 4113, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_300 :
    b6r2a_03a_evBoxOk 4 ⟨4113, 4115, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_301 :
    b6r2a_03a_evBoxOk 4 ⟨4115, 4117, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_302 :
    b6r2a_03a_evBoxOk 4 ⟨4117, 4121, 512, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_303 :
    b6r2a_03a_evBoxOk 4 ⟨4121, 4125, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_304 :
    b6r2a_03a_evBoxOk 4 ⟨4125, 4129, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_305 :
    b6r2a_03a_evBoxOk 4 ⟨4129, 4133, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_306 :
    b6r2a_03a_evBoxOk 4 ⟨4133, 4137, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_307 :
    b6r2a_03a_evBoxOk 4 ⟨4137, 4141, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_308 :
    b6r2a_03a_evBoxOk 4 ⟨4141, 4145, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_309 :
    b6r2a_03a_evBoxOk 4 ⟨4145, 4149, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_310 :
    b6r2a_03a_evBoxOk 4 ⟨4149, 4153, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_311 :
    b6r2a_03a_evBoxOk 4 ⟨4153, 4157, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_312 :
    b6r2a_03a_evBoxOk 4 ⟨4157, 4161, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_313 :
    b6r2a_03a_evBoxOk 4 ⟨4161, 4165, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_314 :
    b6r2a_03a_evBoxOk 4 ⟨4165, 4169, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_315 :
    b6r2a_03a_evBoxOk 4 ⟨4169, 4173, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_316 :
    b6r2a_03a_evBoxOk 4 ⟨4173, 4177, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_317 :
    b6r2a_03a_evBoxOk 4 ⟨4177, 4181, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_318 :
    b6r2a_03a_evBoxOk 4 ⟨4181, 4185, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_319 :
    b6r2a_03a_evBoxOk 4 ⟨4185, 4189, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_320 :
    b6r2a_03a_evBoxOk 4 ⟨4189, 4193, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_321 :
    b6r2a_03a_evBoxOk 4 ⟨4193, 4197, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_322 :
    b6r2a_03a_evBoxOk 4 ⟨4197, 4201, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_323 :
    b6r2a_03a_evBoxOk 4 ⟨4201, 4205, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_324 :
    b6r2a_03a_evBoxOk 4 ⟨4205, 4209, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_325 :
    b6r2a_03a_evBoxOk 4 ⟨4209, 4213, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_326 :
    b6r2a_03a_evBoxOk 4 ⟨4213, 4217, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_327 :
    b6r2a_03a_evBoxOk 4 ⟨4217, 4221, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_328 :
    b6r2a_03a_evBoxOk 4 ⟨4221, 4225, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_329 :
    b6r2a_03a_evBoxOk 4 ⟨4225, 4229, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_330 :
    b6r2a_03a_evBoxOk 4 ⟨4229, 4233, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_331 :
    b6r2a_03a_evBoxOk 4 ⟨4233, 4237, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_332 :
    b6r2a_03a_evBoxOk 4 ⟨4237, 4241, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_333 :
    b6r2a_03a_evBoxOk 4 ⟨4241, 4245, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_334 :
    b6r2a_03a_evBoxOk 4 ⟨4245, 4249, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_335 :
    b6r2a_03a_evBoxOk 4 ⟨4249, 4253, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_336 :
    b6r2a_03a_evBoxOk 4 ⟨4253, 4257, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_337 :
    b6r2a_03a_evBoxOk 4 ⟨4257, 4261, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_338 :
    b6r2a_03a_evBoxOk 4 ⟨4261, 4269, 512, 20, 9, 2⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_339 :
    b6r2a_03a_evBoxOk 4 ⟨4269, 4277, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_340 :
    b6r2a_03a_evBoxOk 4 ⟨4277, 4285, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_341 :
    b6r2a_03a_evBoxOk 4 ⟨4285, 4293, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_342 :
    b6r2a_03a_evBoxOk 4 ⟨4293, 4301, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_343 :
    b6r2a_03a_evBoxOk 4 ⟨4301, 4309, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_344 :
    b6r2a_03a_evBoxOk 4 ⟨4309, 4317, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_345 :
    b6r2a_03a_evBoxOk 4 ⟨4317, 4325, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_346 :
    b6r2a_03a_evBoxOk 4 ⟨4325, 4333, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_347 :
    b6r2a_03a_evBoxOk 4 ⟨4333, 4341, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_348 :
    b6r2a_03a_evBoxOk 4 ⟨4341, 4349, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_349 :
    b6r2a_03a_evBoxOk 4 ⟨4349, 4357, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_350 :
    b6r2a_03a_evBoxOk 4 ⟨4357, 4365, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_351 :
    b6r2a_03a_evBoxOk 4 ⟨4365, 4373, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_352 :
    b6r2a_03a_evBoxOk 4 ⟨4373, 4381, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_353 :
    b6r2a_03a_evBoxOk 4 ⟨4381, 4389, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_354 :
    b6r2a_03a_evBoxOk 4 ⟨4389, 4397, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_355 :
    b6r2a_03a_evBoxOk 4 ⟨4397, 4405, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_356 :
    b6r2a_03a_evBoxOk 4 ⟨4405, 4413, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_357 :
    b6r2a_03a_evBoxOk 4 ⟨4413, 4421, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_358 :
    b6r2a_03a_evBoxOk 4 ⟨4421, 4429, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_359 :
    b6r2a_03a_evBoxOk 4 ⟨4429, 4437, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_360 :
    b6r2a_03a_evBoxOk 4 ⟨4437, 4445, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_361 :
    b6r2a_03a_evBoxOk 4 ⟨4445, 4453, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_362 :
    b6r2a_03a_evBoxOk 4 ⟨4453, 4461, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_363 :
    b6r2a_03a_evBoxOk 4 ⟨4461, 4469, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_364 :
    b6r2a_03a_evBoxOk 4 ⟨4469, 4477, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_365 :
    b6r2a_03a_evBoxOk 4 ⟨4477, 4485, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_366 :
    b6r2a_03a_evBoxOk 4 ⟨4485, 4493, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_367 :
    b6r2a_03a_evBoxOk 4 ⟨4493, 4501, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_368 :
    b6r2a_03a_evBoxOk 4 ⟨4501, 4509, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_369 :
    b6r2a_03a_evBoxOk 4 ⟨4509, 4517, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_370 :
    b6r2a_03a_evBoxOk 4 ⟨4517, 4525, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_371 :
    b6r2a_03a_evBoxOk 4 ⟨4525, 4533, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_372 :
    b6r2a_03a_evBoxOk 4 ⟨4533, 4541, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_373 :
    b6r2a_03a_evBoxOk 4 ⟨4541, 4549, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_374 :
    b6r2a_03a_evBoxOk 4 ⟨4549, 4557, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_375 :
    b6r2a_03a_evBoxOk 4 ⟨4557, 4565, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_376 :
    b6r2a_03a_evBoxOk 4 ⟨4565, 4573, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_377 :
    b6r2a_03a_evBoxOk 4 ⟨4573, 4581, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_378 :
    b6r2a_03a_evBoxOk 4 ⟨4581, 4589, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_379 :
    b6r2a_03a_evBoxOk 4 ⟨4589, 4597, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_380 :
    b6r2a_03a_evBoxOk 4 ⟨4597, 4605, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_381 :
    b6r2a_03a_evBoxOk 4 ⟨4605, 4613, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_382 :
    b6r2a_03a_evBoxOk 4 ⟨4613, 4621, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_383 :
    b6r2a_03a_evBoxOk 4 ⟨4621, 4629, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_384 :
    b6r2a_03a_evBoxOk 4 ⟨4629, 4637, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_385 :
    b6r2a_03a_evBoxOk 4 ⟨4637, 4645, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_386 :
    b6r2a_03a_evBoxOk 4 ⟨4645, 4653, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_387 :
    b6r2a_03a_evBoxOk 4 ⟨4653, 4661, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_388 :
    b6r2a_03a_evBoxOk 4 ⟨4661, 4669, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_389 :
    b6r2a_03a_evBoxOk 4 ⟨4669, 4677, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_390 :
    b6r2a_03a_evBoxOk 4 ⟨4677, 4685, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_391 :
    b6r2a_03a_evBoxOk 4 ⟨4685, 4693, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_392 :
    b6r2a_03a_evBoxOk 4 ⟨4693, 4701, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_393 :
    b6r2a_03a_evBoxOk 4 ⟨4701, 4709, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_394 :
    b6r2a_03a_evBoxOk 4 ⟨4709, 4717, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_395 :
    b6r2a_03a_evBoxOk 4 ⟨4717, 4725, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_396 :
    b6r2a_03a_evBoxOk 4 ⟨4725, 4733, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_397 :
    b6r2a_03a_evBoxOk 4 ⟨4733, 4741, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_398 :
    b6r2a_03a_evBoxOk 4 ⟨4741, 4749, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_399 :
    b6r2a_03a_evBoxOk 4 ⟨4749, 4757, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_400 :
    b6r2a_03a_evBoxOk 4 ⟨4757, 4765, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_401 :
    b6r2a_03a_evBoxOk 4 ⟨4765, 4773, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_402 :
    b6r2a_03a_evBoxOk 4 ⟨4773, 4781, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_403 :
    b6r2a_03a_evBoxOk 4 ⟨4781, 4789, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_404 :
    b6r2a_03a_evBoxOk 4 ⟨4789, 4797, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_405 :
    b6r2a_03a_evBoxOk 4 ⟨4797, 4805, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_406 :
    b6r2a_03a_evBoxOk 4 ⟨4805, 4813, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_407 :
    b6r2a_03a_evBoxOk 4 ⟨4813, 4821, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_408 :
    b6r2a_03a_evBoxOk 4 ⟨4821, 4829, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_409 :
    b6r2a_03a_evBoxOk 4 ⟨4829, 4837, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_410 :
    b6r2a_03a_evBoxOk 4 ⟨4837, 4845, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_411 :
    b6r2a_03a_evBoxOk 4 ⟨4845, 4853, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_412 :
    b6r2a_03a_evBoxOk 4 ⟨4853, 4861, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_413 :
    b6r2a_03a_evBoxOk 4 ⟨4861, 4869, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_414 :
    b6r2a_03a_evBoxOk 4 ⟨4869, 4877, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_415 :
    b6r2a_03a_evBoxOk 4 ⟨4877, 4885, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_416 :
    b6r2a_03a_evBoxOk 4 ⟨4885, 4893, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_417 :
    b6r2a_03a_evBoxOk 4 ⟨4893, 4901, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_418 :
    b6r2a_03a_evBoxOk 4 ⟨4901, 4909, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_419 :
    b6r2a_03a_evBoxOk 4 ⟨4909, 4917, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_420 :
    b6r2a_03a_evBoxOk 4 ⟨4917, 4925, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_421 :
    b6r2a_03a_evBoxOk 4 ⟨4925, 4933, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_422 :
    b6r2a_03a_evBoxOk 4 ⟨4933, 4941, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_423 :
    b6r2a_03a_evBoxOk 4 ⟨4941, 4949, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_424 :
    b6r2a_03a_evBoxOk 4 ⟨4949, 4957, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_425 :
    b6r2a_03a_evBoxOk 4 ⟨4957, 4965, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_426 :
    b6r2a_03a_evBoxOk 4 ⟨4965, 4973, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_427 :
    b6r2a_03a_evBoxOk 4 ⟨4973, 4981, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_428 :
    b6r2a_03a_evBoxOk 4 ⟨4981, 4989, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_429 :
    b6r2a_03a_evBoxOk 4 ⟨4989, 4997, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_430 :
    b6r2a_03a_evBoxOk 4 ⟨4997, 5005, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_431 :
    b6r2a_03a_evBoxOk 4 ⟨5005, 5013, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_432 :
    b6r2a_03a_evBoxOk 4 ⟨5013, 5021, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_433 :
    b6r2a_03a_evBoxOk 4 ⟨5021, 5029, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_434 :
    b6r2a_03a_evBoxOk 4 ⟨5029, 5037, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_435 :
    b6r2a_03a_evBoxOk 4 ⟨5037, 5045, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_436 :
    b6r2a_03a_evBoxOk 4 ⟨5045, 5053, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_437 :
    b6r2a_03a_evBoxOk 4 ⟨5053, 5061, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_438 :
    b6r2a_03a_evBoxOk 4 ⟨5061, 5069, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_439 :
    b6r2a_03a_evBoxOk 4 ⟨5069, 5077, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_440 :
    b6r2a_03a_evBoxOk 4 ⟨5077, 5085, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_441 :
    b6r2a_03a_evBoxOk 4 ⟨5085, 5093, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_442 :
    b6r2a_03a_evBoxOk 4 ⟨5093, 5101, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_443 :
    b6r2a_03a_evBoxOk 4 ⟨5101, 5109, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_444 :
    b6r2a_03a_evBoxOk 4 ⟨5109, 5117, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_445 :
    b6r2a_03a_evBoxOk 4 ⟨5117, 5125, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_446 :
    b6r2a_03a_evBoxOk 4 ⟨5125, 5133, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_447 :
    b6r2a_03a_evBoxOk 4 ⟨5133, 5141, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_448 :
    b6r2a_03a_evBoxOk 4 ⟨5141, 5149, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_449 :
    b6r2a_03a_evBoxOk 4 ⟨5149, 5157, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_450 :
    b6r2a_03a_evBoxOk 4 ⟨5157, 5165, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_451 :
    b6r2a_03a_evBoxOk 4 ⟨5165, 5173, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_452 :
    b6r2a_03a_evBoxOk 4 ⟨5173, 5181, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_453 :
    b6r2a_03a_evBoxOk 4 ⟨5181, 5189, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_454 :
    b6r2a_03a_evBoxOk 4 ⟨5189, 5193, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_455 :
    b6r2a_03a_evBoxOk 4 ⟨5193, 5197, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_456 :
    b6r2a_03a_evBoxOk 4 ⟨5197, 5201, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_457 :
    b6r2a_03a_evBoxOk 4 ⟨5201, 5205, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_458 :
    b6r2a_03a_evBoxOk 4 ⟨5205, 5209, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_459 :
    b6r2a_03a_evBoxOk 4 ⟨5209, 5213, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_460 :
    b6r2a_03a_evBoxOk 4 ⟨5213, 5217, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_461 :
    b6r2a_03a_evBoxOk 4 ⟨5217, 5221, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_462 :
    b6r2a_03a_evBoxOk 4 ⟨5221, 5225, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_463 :
    b6r2a_03a_evBoxOk 4 ⟨5225, 5229, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_464 :
    b6r2a_03a_evBoxOk 4 ⟨5229, 5233, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_465 :
    b6r2a_03a_evBoxOk 4 ⟨5233, 5237, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_466 :
    b6r2a_03a_evBoxOk 4 ⟨5237, 5241, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_467 :
    b6r2a_03a_evBoxOk 4 ⟨5241, 5245, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_468 :
    b6r2a_03a_evBoxOk 4 ⟨5245, 5249, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_469 :
    b6r2a_03a_evBoxOk 4 ⟨5249, 5253, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_470 :
    b6r2a_03a_evBoxOk 4 ⟨5253, 5257, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_471 :
    b6r2a_03a_evBoxOk 4 ⟨5257, 5261, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_472 :
    b6r2a_03a_evBoxOk 4 ⟨5261, 5265, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_473 :
    b6r2a_03a_evBoxOk 4 ⟨5265, 5269, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_474 :
    b6r2a_03a_evBoxOk 4 ⟨5269, 5273, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_475 :
    b6r2a_03a_evBoxOk 4 ⟨5273, 5277, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_476 :
    b6r2a_03a_evBoxOk 4 ⟨5277, 5281, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_477 :
    b6r2a_03a_evBoxOk 4 ⟨5281, 5285, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_478 :
    b6r2a_03a_evBoxOk 4 ⟨5285, 5289, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_479 :
    b6r2a_03a_evBoxOk 4 ⟨5289, 5293, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_480 :
    b6r2a_03a_evBoxOk 4 ⟨5293, 5297, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_481 :
    b6r2a_03a_evBoxOk 4 ⟨5297, 5301, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_482 :
    b6r2a_03a_evBoxOk 4 ⟨5301, 5305, 512, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_483 :
    b6r2a_03a_evBoxOk 4 ⟨5305, 5309, 512, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_484 :
    b6r2a_03a_evBoxOk 4 ⟨5309, 5313, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_485 :
    b6r2a_03a_evBoxOk 4 ⟨5313, 5317, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_486 :
    b6r2a_03a_evBoxOk 4 ⟨5317, 5321, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_487 :
    b6r2a_03a_evBoxOk 4 ⟨5321, 5325, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_488 :
    b6r2a_03a_evBoxOk 4 ⟨5325, 5329, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_489 :
    b6r2a_03a_evBoxOk 4 ⟨5329, 5333, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_490 :
    b6r2a_03a_evBoxOk 4 ⟨5333, 5337, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_491 :
    b6r2a_03a_evBoxOk 4 ⟨5337, 5341, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_492 :
    b6r2a_03a_evBoxOk 4 ⟨5341, 5345, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_493 :
    b6r2a_03a_evBoxOk 4 ⟨5345, 5349, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_494 :
    b6r2a_03a_evBoxOk 4 ⟨5349, 5353, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_495 :
    b6r2a_03a_evBoxOk 4 ⟨5353, 5357, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_496 :
    b6r2a_03a_evBoxOk 4 ⟨5357, 5361, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_497 :
    b6r2a_03a_evBoxOk 4 ⟨5361, 5365, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_498 :
    b6r2a_03a_evBoxOk 4 ⟨5365, 5369, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_499 :
    b6r2a_03a_evBoxOk 4 ⟨5369, 5373, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_500 :
    b6r2a_03a_evBoxOk 4 ⟨5373, 5377, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_501 :
    b6r2a_03a_evBoxOk 4 ⟨5377, 5381, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_502 :
    b6r2a_03a_evBoxOk 4 ⟨5381, 5385, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_503 :
    b6r2a_03a_evBoxOk 4 ⟨5385, 5389, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_504 :
    b6r2a_03a_evBoxOk 4 ⟨5389, 5393, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_505 :
    b6r2a_03a_evBoxOk 4 ⟨5393, 5397, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_506 :
    b6r2a_03a_evBoxOk 4 ⟨5397, 5401, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_507 :
    b6r2a_03a_evBoxOk 4 ⟨5401, 5405, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_508 :
    b6r2a_03a_evBoxOk 4 ⟨5405, 5413, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_509 :
    b6r2a_03a_evBoxOk 4 ⟨5413, 5421, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_510 :
    b6r2a_03a_evBoxOk 4 ⟨5421, 5429, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_511 :
    b6r2a_03a_evBoxOk 4 ⟨5429, 5437, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_512 :
    b6r2a_03a_evBoxOk 4 ⟨5437, 5445, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_513 :
    b6r2a_03a_evBoxOk 4 ⟨5445, 5453, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_514 :
    b6r2a_03a_evBoxOk 4 ⟨5453, 5461, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_515 :
    b6r2a_03a_evBoxOk 4 ⟨5461, 5469, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_516 :
    b6r2a_03a_evBoxOk 4 ⟨5469, 5477, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_517 :
    b6r2a_03a_evBoxOk 4 ⟨5477, 5485, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_518 :
    b6r2a_03a_evBoxOk 4 ⟨5485, 5493, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_519 :
    b6r2a_03a_evBoxOk 4 ⟨5493, 5501, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_520 :
    b6r2a_03a_evBoxOk 4 ⟨5501, 5509, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_521 :
    b6r2a_03a_evBoxOk 4 ⟨5509, 5517, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_522 :
    b6r2a_03a_evBoxOk 4 ⟨5517, 5525, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_523 :
    b6r2a_03a_evBoxOk 4 ⟨5525, 5533, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_524 :
    b6r2a_03a_evBoxOk 4 ⟨5533, 5541, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_525 :
    b6r2a_03a_evBoxOk 4 ⟨5541, 5549, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_526 :
    b6r2a_03a_evBoxOk 4 ⟨5549, 5557, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_527 :
    b6r2a_03a_evBoxOk 4 ⟨5557, 5565, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_528 :
    b6r2a_03a_evBoxOk 4 ⟨5565, 5581, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_529 :
    b6r2a_03a_evBoxOk 4 ⟨5581, 5597, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_530 :
    b6r2a_03a_evBoxOk 4 ⟨5597, 5613, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_531 :
    b6r2a_03a_evBoxOk 4 ⟨5613, 5629, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_532 :
    b6r2a_03a_evBoxOk 4 ⟨5629, 5645, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_533 :
    b6r2a_03a_evBoxOk 4 ⟨5645, 5661, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_534 :
    b6r2a_03a_evBoxOk 4 ⟨5661, 5677, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_535 :
    b6r2a_03a_evBoxOk 4 ⟨5677, 5693, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_536 :
    b6r2a_03a_evBoxOk 4 ⟨5693, 5709, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_537 :
    b6r2a_03a_evBoxOk 4 ⟨5709, 5725, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_538 :
    b6r2a_03a_evBoxOk 4 ⟨5725, 5741, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_539 :
    b6r2a_03a_evBoxOk 4 ⟨5741, 5757, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_540 :
    b6r2a_03a_evBoxOk 4 ⟨5757, 5773, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_541 :
    b6r2a_03a_evBoxOk 4 ⟨5773, 5789, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_542 :
    b6r2a_03a_evBoxOk 4 ⟨5789, 5805, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_543 :
    b6r2a_03a_evBoxOk 4 ⟨5805, 5821, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_544 :
    b6r2a_03a_evBoxOk 4 ⟨5821, 5837, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_545 :
    b6r2a_03a_evBoxOk 4 ⟨5837, 5853, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_546 :
    b6r2a_03a_evBoxOk 4 ⟨5853, 5869, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_547 :
    b6r2a_03a_evBoxOk 4 ⟨5869, 5885, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_548 :
    b6r2a_03a_evBoxOk 4 ⟨5885, 5901, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_549 :
    b6r2a_03a_evBoxOk 4 ⟨5901, 5917, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_550 :
    b6r2a_03a_evBoxOk 4 ⟨5917, 5949, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_551 :
    b6r2a_03a_evBoxOk 4 ⟨5949, 5981, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_552 :
    b6r2a_03a_evBoxOk 4 ⟨5981, 6013, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_553 :
    b6r2a_03a_evBoxOk 4 ⟨6013, 6045, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_554 :
    b6r2a_03a_evBoxOk 4 ⟨6045, 6077, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_555 :
    b6r2a_03a_evBoxOk 4 ⟨6077, 6109, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_556 :
    b6r2a_03a_evBoxOk 4 ⟨6109, 6141, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_557 :
    b6r2a_03a_evBoxOk 4 ⟨6141, 6173, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_558 :
    b6r2a_03a_evBoxOk 4 ⟨6173, 6205, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_559 :
    b6r2a_03a_evBoxOk 4 ⟨6205, 6237, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_560 :
    b6r2a_03a_evBoxOk 4 ⟨6237, 6269, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_561 :
    b6r2a_03a_evBoxOk 4 ⟨6269, 6301, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_562 :
    b6r2a_03a_evBoxOk 4 ⟨6301, 6333, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_563 :
    b6r2a_03a_evBoxOk 4 ⟨6333, 6365, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_564 :
    b6r2a_03a_evBoxOk 4 ⟨6365, 6397, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_565 :
    b6r2a_03a_evBoxOk 4 ⟨6397, 6429, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_566 :
    b6r2a_03a_evBoxOk 4 ⟨6429, 6461, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_567 :
    b6r2a_03a_evBoxOk 4 ⟨6461, 6493, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_568 :
    b6r2a_03a_evBoxOk 4 ⟨6493, 6525, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_569 :
    b6r2a_03a_evBoxOk 4 ⟨6525, 6557, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_570 :
    b6r2a_03a_evBoxOk 4 ⟨6557, 6621, 512, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_571 :
    b6r2a_03a_evBoxOk 4 ⟨6621, 6685, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_572 :
    b6r2a_03a_evBoxOk 4 ⟨6685, 6749, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_573 :
    b6r2a_03a_evBoxOk 4 ⟨6749, 6813, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_574 :
    b6r2a_03a_evBoxOk 4 ⟨6813, 6877, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_575 :
    b6r2a_03a_evBoxOk 4 ⟨6877, 6941, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_576 :
    b6r2a_03a_evBoxOk 4 ⟨6941, 7005, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_577 :
    b6r2a_03a_evBoxOk 4 ⟨7005, 7069, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_578 :
    b6r2a_03a_evBoxOk 4 ⟨7069, 7133, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_579 :
    b6r2a_03a_evBoxOk 4 ⟨7133, 7197, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_580 :
    b6r2a_03a_evBoxOk 4 ⟨7197, 7261, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_581 :
    b6r2a_03a_evBoxOk 4 ⟨7261, 7325, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_582 :
    b6r2a_03a_evBoxOk 4 ⟨7325, 7389, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_583 :
    b6r2a_03a_evBoxOk 4 ⟨7389, 7453, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_584 :
    b6r2a_03a_evBoxOk 4 ⟨7453, 7517, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_585 :
    b6r2a_03a_evBoxOk 4 ⟨7517, 7581, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_586 :
    b6r2a_03a_evBoxOk 4 ⟨7581, 7645, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_587 :
    b6r2a_03a_evBoxOk 4 ⟨7645, 7709, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_588 :
    b6r2a_03a_evBoxOk 4 ⟨7709, 7773, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_589 :
    b6r2a_03a_evBoxOk 4 ⟨7773, 7901, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_590 :
    b6r2a_03a_evBoxOk 4 ⟨7901, 8029, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_591 :
    b6r2a_03a_evBoxOk 4 ⟨8029, 8157, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_592 :
    b6r2a_03a_evBoxOk 4 ⟨8157, 8285, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_593 :
    b6r2a_03a_evBoxOk 4 ⟨8285, 8413, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_594 :
    b6r2a_03a_evBoxOk 4 ⟨8413, 8541, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_595 :
    b6r2a_03a_evBoxOk 4 ⟨8541, 8669, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_596 :
    b6r2a_03a_evBoxOk 4 ⟨8669, 8797, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_597 :
    b6r2a_03a_evBoxOk 4 ⟨8797, 8925, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_598 :
    b6r2a_03a_evBoxOk 4 ⟨8925, 9053, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_599 :
    b6r2a_03a_evBoxOk 4 ⟨9053, 9181, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_600 :
    b6r2a_03a_evBoxOk 4 ⟨9181, 9309, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_601 :
    b6r2a_03a_evBoxOk 4 ⟨9309, 9437, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_602 :
    b6r2a_03a_evBoxOk 4 ⟨9437, 9565, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_603 :
    b6r2a_03a_evBoxOk 4 ⟨9565, 9693, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_604 :
    b6r2a_03a_evBoxOk 4 ⟨9693, 9821, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_605 :
    b6r2a_03a_evBoxOk 4 ⟨9821, 10077, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_606 :
    b6r2a_03a_evBoxOk 4 ⟨10077, 10333, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_607 :
    b6r2a_03a_evBoxOk 4 ⟨10333, 10589, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_608 :
    b6r2a_03a_evBoxOk 4 ⟨10589, 10845, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_609 :
    b6r2a_03a_evBoxOk 4 ⟨10845, 11101, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_610 :
    b6r2a_03a_evBoxOk 4 ⟨11101, 11357, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_611 :
    b6r2a_03a_evBoxOk 4 ⟨11357, 11613, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_612 :
    b6r2a_03a_evBoxOk 4 ⟨11613, 11869, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_613 :
    b6r2a_03a_evBoxOk 4 ⟨11869, 12125, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_614 :
    b6r2a_03a_evBoxOk 4 ⟨12125, 12381, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_615 :
    b6r2a_03a_evBoxOk 4 ⟨12381, 12637, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_616 :
    b6r2a_03a_evBoxOk 4 ⟨12637, 12893, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_617 :
    b6r2a_03a_evBoxOk 4 ⟨12893, 13149, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_618 :
    b6r2a_03a_evBoxOk 4 ⟨13149, 13405, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_619 :
    b6r2a_03a_evBoxOk 4 ⟨13405, 13661, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_620 :
    b6r2a_03a_evBoxOk 4 ⟨13661, 13917, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_621 :
    b6r2a_03a_evBoxOk 4 ⟨13917, 14429, 512, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_622 :
    b6r2a_03a_evBoxOk 4 ⟨14429, 14941, 512, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_623 :
    b6r2a_03a_evBoxOk 4 ⟨14941, 15453, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_624 :
    b6r2a_03a_evBoxOk 4 ⟨15453, 15965, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_625 :
    b6r2a_03a_evBoxOk 4 ⟨15965, 16477, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_626 :
    b6r2a_03a_evBoxOk 4 ⟨16477, 16989, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_627 :
    b6r2a_03a_evBoxOk 4 ⟨16989, 17501, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_628 :
    b6r2a_03a_evBoxOk 4 ⟨17501, 18013, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_629 :
    b6r2a_03a_evBoxOk 4 ⟨18013, 18525, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_630 :
    b6r2a_03a_evBoxOk 4 ⟨18525, 19037, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_631 :
    b6r2a_03a_evBoxOk 4 ⟨19037, 19549, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_632 :
    b6r2a_03a_evBoxOk 4 ⟨19549, 20061, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_633 :
    b6r2a_03a_evBoxOk 4 ⟨20061, 20573, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_634 :
    b6r2a_03a_evBoxOk 4 ⟨20573, 21085, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_635 :
    b6r2a_03a_evBoxOk 4 ⟨21085, 21597, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_636 :
    b6r2a_03a_evBoxOk 4 ⟨21597, 22109, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_637 :
    b6r2a_03a_evBoxOk 4 ⟨22109, 22621, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_638 :
    b6r2a_03a_evBoxOk 4 ⟨22621, 23133, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_639 :
    b6r2a_03a_evBoxOk 4 ⟨23133, 23645, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_640 :
    b6r2a_03a_evBoxOk 4 ⟨23645, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      2735 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      5 1 (b6r2a_03a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_59 <|
  hr
private theorem b6r2a_03a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      3097 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      2735 512 (b6r2a_03a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_119 <|
  hr
private theorem b6r2a_03a_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      3733 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      3097 512 (b6r2a_03a_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_179 <|
  hr
private theorem b6r2a_03a_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      3973 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      3733 512 (b6r2a_03a_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_239 <|
  hr
private theorem b6r2a_03a_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      4113 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      3973 512 (b6r2a_03a_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_299 <|
  hr
private theorem b6r2a_03a_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      4437 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      4113 512 (b6r2a_03a_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_359 <|
  hr
private theorem b6r2a_03a_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      4917 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      4437 512 (b6r2a_03a_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_419 <|
  hr
private theorem b6r2a_03a_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      5293 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      4917 512 (b6r2a_03a_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_479 <|
  hr
private theorem b6r2a_03a_ev4_ok_s8 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      5757 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      5293 512 (b6r2a_03a_ev4_boxes_c8 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_521 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_522 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_523 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_524 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_525 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_526 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_527 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_528 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_529 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_530 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_531 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_532 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_533 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_534 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_535 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_536 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_537 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_538 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_539 <|
  hr
private theorem b6r2a_03a_ev4_ok_s9 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      9181 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      5757 512 (b6r2a_03a_ev4_boxes_c9 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_540 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_541 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_542 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_543 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_544 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_545 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_546 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_547 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_548 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_549 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_550 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_551 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_552 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_553 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_554 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_555 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_556 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_557 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_558 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_559 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_560 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_561 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_562 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_563 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_564 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_565 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_566 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_567 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_568 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_569 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_570 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_571 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_572 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_573 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_574 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_575 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_576 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_577 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_578 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_579 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_580 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_581 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_582 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_583 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_584 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_585 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_586 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_587 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_588 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_589 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_590 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_591 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_592 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_593 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_594 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_595 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_596 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_597 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_598 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_599 <|
  hr
private theorem b6r2a_03a_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      9181 512 b6r2a_03a_ev4_boxes_c10 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_600 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_601 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_602 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_603 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_604 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_605 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_606 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_607 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_608 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_609 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_610 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_611 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_612 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_613 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_614 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_615 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_616 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_617 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_618 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_619 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_620 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_621 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_622 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_623 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_624 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_625 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_626 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_627 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_628 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_629 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_630 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_631 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_632 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_633 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_634 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_635 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_636 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_637 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_638 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_639 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_ev4_640 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r2a_03a_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_m11 b6r2a_03a_m12 b6r2a_03a_m22
      b6r2a_03a_m11Col b6r2a_03a_m12Col b6r2a_03a_m22Col
      b6r2a_03a_hsI b6r2a_03a_hσI b6r2a_03a_heI
      4 48 1
      5 1 b6r2a_03a_ev4_boxes = true :=
  b6r2a_03a_ev4_ok_s0 <|
  b6r2a_03a_ev4_ok_s1 <|
  b6r2a_03a_ev4_ok_s2 <|
  b6r2a_03a_ev4_ok_s3 <|
  b6r2a_03a_ev4_ok_s4 <|
  b6r2a_03a_ev4_ok_s5 <|
  b6r2a_03a_ev4_ok_s6 <|
  b6r2a_03a_ev4_ok_s7 <|
  b6r2a_03a_ev4_ok_s8 <|
  b6r2a_03a_ev4_ok_s9 <|
  b6r2a_03a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
