/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0803aCore

/-!
# Mixed Even Chunk 2 for `[0.515,0.5155]x[1.3995,1.4]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t08_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_03a_ev4_0 :
    m9t08_03a_evBoxOk 4 ⟨2560, 2561, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_1 :
    m9t08_03a_evBoxOk 4 ⟨2561, 2562, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_2 :
    m9t08_03a_evBoxOk 4 ⟨2562, 2563, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_3 :
    m9t08_03a_evBoxOk 4 ⟨2563, 2564, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_4 :
    m9t08_03a_evBoxOk 4 ⟨2564, 2565, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_5 :
    m9t08_03a_evBoxOk 4 ⟨2565, 2566, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_6 :
    m9t08_03a_evBoxOk 4 ⟨2566, 2567, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_7 :
    m9t08_03a_evBoxOk 4 ⟨2567, 2568, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_8 :
    m9t08_03a_evBoxOk 4 ⟨2568, 2569, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_9 :
    m9t08_03a_evBoxOk 4 ⟨2569, 2570, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_10 :
    m9t08_03a_evBoxOk 4 ⟨2570, 2571, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_11 :
    m9t08_03a_evBoxOk 4 ⟨2571, 2572, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_12 :
    m9t08_03a_evBoxOk 4 ⟨2572, 2573, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_13 :
    m9t08_03a_evBoxOk 4 ⟨2573, 2574, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_14 :
    m9t08_03a_evBoxOk 4 ⟨2574, 2575, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_15 :
    m9t08_03a_evBoxOk 4 ⟨2575, 2577, 512, 32, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_16 :
    m9t08_03a_evBoxOk 4 ⟨2577, 2579, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_17 :
    m9t08_03a_evBoxOk 4 ⟨2579, 2581, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_18 :
    m9t08_03a_evBoxOk 4 ⟨2581, 2583, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_19 :
    m9t08_03a_evBoxOk 4 ⟨2583, 2585, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_20 :
    m9t08_03a_evBoxOk 4 ⟨2585, 2587, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_21 :
    m9t08_03a_evBoxOk 4 ⟨2587, 2589, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_22 :
    m9t08_03a_evBoxOk 4 ⟨2589, 2593, 512, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_23 :
    m9t08_03a_evBoxOk 4 ⟨2593, 2597, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_24 :
    m9t08_03a_evBoxOk 4 ⟨2597, 2601, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_25 :
    m9t08_03a_evBoxOk 4 ⟨2601, 2605, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_26 :
    m9t08_03a_evBoxOk 4 ⟨2605, 2609, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_27 :
    m9t08_03a_evBoxOk 4 ⟨2609, 2613, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_28 :
    m9t08_03a_evBoxOk 4 ⟨2613, 2617, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_29 :
    m9t08_03a_evBoxOk 4 ⟨2617, 2621, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_30 :
    m9t08_03a_evBoxOk 4 ⟨2621, 2625, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_31 :
    m9t08_03a_evBoxOk 4 ⟨2625, 2629, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_32 :
    m9t08_03a_evBoxOk 4 ⟨2629, 2633, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_33 :
    m9t08_03a_evBoxOk 4 ⟨2633, 2637, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_34 :
    m9t08_03a_evBoxOk 4 ⟨2637, 2641, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_35 :
    m9t08_03a_evBoxOk 4 ⟨2641, 2645, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_36 :
    m9t08_03a_evBoxOk 4 ⟨2645, 2649, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_37 :
    m9t08_03a_evBoxOk 4 ⟨2649, 2653, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_38 :
    m9t08_03a_evBoxOk 4 ⟨2653, 2657, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_39 :
    m9t08_03a_evBoxOk 4 ⟨2657, 2661, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_40 :
    m9t08_03a_evBoxOk 4 ⟨2661, 2665, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_41 :
    m9t08_03a_evBoxOk 4 ⟨2665, 2669, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_42 :
    m9t08_03a_evBoxOk 4 ⟨2669, 2673, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_43 :
    m9t08_03a_evBoxOk 4 ⟨2673, 2677, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_44 :
    m9t08_03a_evBoxOk 4 ⟨2677, 2681, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_45 :
    m9t08_03a_evBoxOk 4 ⟨2681, 2685, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_46 :
    m9t08_03a_evBoxOk 4 ⟨2685, 2689, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_47 :
    m9t08_03a_evBoxOk 4 ⟨2689, 2693, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_48 :
    m9t08_03a_evBoxOk 4 ⟨2693, 2697, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_49 :
    m9t08_03a_evBoxOk 4 ⟨2697, 2701, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_50 :
    m9t08_03a_evBoxOk 4 ⟨2701, 2705, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_51 :
    m9t08_03a_evBoxOk 4 ⟨2705, 2709, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_52 :
    m9t08_03a_evBoxOk 4 ⟨2709, 2713, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_53 :
    m9t08_03a_evBoxOk 4 ⟨2713, 2717, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_54 :
    m9t08_03a_evBoxOk 4 ⟨2717, 2721, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_55 :
    m9t08_03a_evBoxOk 4 ⟨2721, 2725, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_56 :
    m9t08_03a_evBoxOk 4 ⟨2725, 2729, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_57 :
    m9t08_03a_evBoxOk 4 ⟨2729, 2733, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_58 :
    m9t08_03a_evBoxOk 4 ⟨2733, 2737, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_59 :
    m9t08_03a_evBoxOk 4 ⟨2737, 2741, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_60 :
    m9t08_03a_evBoxOk 4 ⟨2741, 2745, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_61 :
    m9t08_03a_evBoxOk 4 ⟨2745, 2749, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_62 :
    m9t08_03a_evBoxOk 4 ⟨2749, 2753, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_63 :
    m9t08_03a_evBoxOk 4 ⟨2753, 2757, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_64 :
    m9t08_03a_evBoxOk 4 ⟨2757, 2761, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_65 :
    m9t08_03a_evBoxOk 4 ⟨2761, 2765, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_66 :
    m9t08_03a_evBoxOk 4 ⟨2765, 2769, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_67 :
    m9t08_03a_evBoxOk 4 ⟨2769, 2773, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_68 :
    m9t08_03a_evBoxOk 4 ⟨2773, 2777, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_69 :
    m9t08_03a_evBoxOk 4 ⟨2777, 2785, 512, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_70 :
    m9t08_03a_evBoxOk 4 ⟨2785, 2793, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_71 :
    m9t08_03a_evBoxOk 4 ⟨2793, 2801, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_72 :
    m9t08_03a_evBoxOk 4 ⟨2801, 2809, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_73 :
    m9t08_03a_evBoxOk 4 ⟨2809, 2817, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_74 :
    m9t08_03a_evBoxOk 4 ⟨2817, 2825, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_75 :
    m9t08_03a_evBoxOk 4 ⟨2825, 2833, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_76 :
    m9t08_03a_evBoxOk 4 ⟨2833, 2841, 512, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_77 :
    m9t08_03a_evBoxOk 4 ⟨2841, 2849, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_78 :
    m9t08_03a_evBoxOk 4 ⟨2849, 2857, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_79 :
    m9t08_03a_evBoxOk 4 ⟨2857, 2865, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_80 :
    m9t08_03a_evBoxOk 4 ⟨2865, 2873, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_81 :
    m9t08_03a_evBoxOk 4 ⟨2873, 2881, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_82 :
    m9t08_03a_evBoxOk 4 ⟨2881, 2889, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_83 :
    m9t08_03a_evBoxOk 4 ⟨2889, 2897, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_84 :
    m9t08_03a_evBoxOk 4 ⟨2897, 2905, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_85 :
    m9t08_03a_evBoxOk 4 ⟨2905, 2913, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_86 :
    m9t08_03a_evBoxOk 4 ⟨2913, 2921, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_87 :
    m9t08_03a_evBoxOk 4 ⟨2921, 2929, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_88 :
    m9t08_03a_evBoxOk 4 ⟨2929, 2937, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_89 :
    m9t08_03a_evBoxOk 4 ⟨2937, 2945, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_90 :
    m9t08_03a_evBoxOk 4 ⟨2945, 2953, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_91 :
    m9t08_03a_evBoxOk 4 ⟨2953, 2961, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_92 :
    m9t08_03a_evBoxOk 4 ⟨2961, 2969, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_93 :
    m9t08_03a_evBoxOk 4 ⟨2969, 2977, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_94 :
    m9t08_03a_evBoxOk 4 ⟨2977, 2985, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_95 :
    m9t08_03a_evBoxOk 4 ⟨2985, 2993, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_96 :
    m9t08_03a_evBoxOk 4 ⟨2993, 3001, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_97 :
    m9t08_03a_evBoxOk 4 ⟨3001, 3009, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_98 :
    m9t08_03a_evBoxOk 4 ⟨3009, 3017, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_99 :
    m9t08_03a_evBoxOk 4 ⟨3017, 3025, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_100 :
    m9t08_03a_evBoxOk 4 ⟨3025, 3033, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_101 :
    m9t08_03a_evBoxOk 4 ⟨3033, 3041, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_102 :
    m9t08_03a_evBoxOk 4 ⟨3041, 3049, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_103 :
    m9t08_03a_evBoxOk 4 ⟨3049, 3057, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_104 :
    m9t08_03a_evBoxOk 4 ⟨3057, 3065, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_105 :
    m9t08_03a_evBoxOk 4 ⟨3065, 3073, 512, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_106 :
    m9t08_03a_evBoxOk 4 ⟨3073, 3081, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_107 :
    m9t08_03a_evBoxOk 4 ⟨3081, 3089, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_108 :
    m9t08_03a_evBoxOk 4 ⟨3089, 3097, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_109 :
    m9t08_03a_evBoxOk 4 ⟨3097, 3105, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_110 :
    m9t08_03a_evBoxOk 4 ⟨3105, 3113, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_111 :
    m9t08_03a_evBoxOk 4 ⟨3113, 3121, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_112 :
    m9t08_03a_evBoxOk 4 ⟨3121, 3129, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_113 :
    m9t08_03a_evBoxOk 4 ⟨3129, 3137, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_114 :
    m9t08_03a_evBoxOk 4 ⟨3137, 3145, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_115 :
    m9t08_03a_evBoxOk 4 ⟨3145, 3153, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_116 :
    m9t08_03a_evBoxOk 4 ⟨3153, 3161, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_117 :
    m9t08_03a_evBoxOk 4 ⟨3161, 3169, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_118 :
    m9t08_03a_evBoxOk 4 ⟨3169, 3177, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_119 :
    m9t08_03a_evBoxOk 4 ⟨3177, 3185, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_120 :
    m9t08_03a_evBoxOk 4 ⟨3185, 3193, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_121 :
    m9t08_03a_evBoxOk 4 ⟨3193, 3201, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_122 :
    m9t08_03a_evBoxOk 4 ⟨3201, 3209, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_123 :
    m9t08_03a_evBoxOk 4 ⟨3209, 3217, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_124 :
    m9t08_03a_evBoxOk 4 ⟨3217, 3225, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_125 :
    m9t08_03a_evBoxOk 4 ⟨3225, 3233, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_126 :
    m9t08_03a_evBoxOk 4 ⟨3233, 3241, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_127 :
    m9t08_03a_evBoxOk 4 ⟨3241, 3249, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_128 :
    m9t08_03a_evBoxOk 4 ⟨3249, 3257, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_129 :
    m9t08_03a_evBoxOk 4 ⟨3257, 3265, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_130 :
    m9t08_03a_evBoxOk 4 ⟨3265, 3273, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_131 :
    m9t08_03a_evBoxOk 4 ⟨3273, 3281, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_132 :
    m9t08_03a_evBoxOk 4 ⟨3281, 3289, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_133 :
    m9t08_03a_evBoxOk 4 ⟨3289, 3297, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_134 :
    m9t08_03a_evBoxOk 4 ⟨3297, 3305, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_135 :
    m9t08_03a_evBoxOk 4 ⟨3305, 3313, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_136 :
    m9t08_03a_evBoxOk 4 ⟨3313, 3321, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_137 :
    m9t08_03a_evBoxOk 4 ⟨3321, 3329, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_138 :
    m9t08_03a_evBoxOk 4 ⟨3329, 3337, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_139 :
    m9t08_03a_evBoxOk 4 ⟨3337, 3345, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_140 :
    m9t08_03a_evBoxOk 4 ⟨3345, 3353, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_141 :
    m9t08_03a_evBoxOk 4 ⟨3353, 3361, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_142 :
    m9t08_03a_evBoxOk 4 ⟨3361, 3369, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_143 :
    m9t08_03a_evBoxOk 4 ⟨3369, 3377, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_144 :
    m9t08_03a_evBoxOk 4 ⟨3377, 3385, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_145 :
    m9t08_03a_evBoxOk 4 ⟨3385, 3393, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_146 :
    m9t08_03a_evBoxOk 4 ⟨3393, 3401, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_147 :
    m9t08_03a_evBoxOk 4 ⟨3401, 3409, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_148 :
    m9t08_03a_evBoxOk 4 ⟨3409, 3417, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_149 :
    m9t08_03a_evBoxOk 4 ⟨3417, 3425, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_150 :
    m9t08_03a_evBoxOk 4 ⟨3425, 3433, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_151 :
    m9t08_03a_evBoxOk 4 ⟨3433, 3441, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_152 :
    m9t08_03a_evBoxOk 4 ⟨3441, 3449, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_153 :
    m9t08_03a_evBoxOk 4 ⟨3449, 3457, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_154 :
    m9t08_03a_evBoxOk 4 ⟨3457, 3465, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_155 :
    m9t08_03a_evBoxOk 4 ⟨3465, 3473, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_156 :
    m9t08_03a_evBoxOk 4 ⟨3473, 3481, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_157 :
    m9t08_03a_evBoxOk 4 ⟨3481, 3489, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_158 :
    m9t08_03a_evBoxOk 4 ⟨3489, 3497, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_159 :
    m9t08_03a_evBoxOk 4 ⟨3497, 3505, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_160 :
    m9t08_03a_evBoxOk 4 ⟨3505, 3513, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_161 :
    m9t08_03a_evBoxOk 4 ⟨3513, 3521, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_162 :
    m9t08_03a_evBoxOk 4 ⟨3521, 3529, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_163 :
    m9t08_03a_evBoxOk 4 ⟨3529, 3537, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_164 :
    m9t08_03a_evBoxOk 4 ⟨3537, 3545, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_165 :
    m9t08_03a_evBoxOk 4 ⟨3545, 3553, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_166 :
    m9t08_03a_evBoxOk 4 ⟨3553, 3561, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_167 :
    m9t08_03a_evBoxOk 4 ⟨3561, 3569, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_168 :
    m9t08_03a_evBoxOk 4 ⟨3569, 3577, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_169 :
    m9t08_03a_evBoxOk 4 ⟨3577, 3581, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_170 :
    m9t08_03a_evBoxOk 4 ⟨3581, 3585, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_171 :
    m9t08_03a_evBoxOk 4 ⟨3585, 3589, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_172 :
    m9t08_03a_evBoxOk 4 ⟨3589, 3593, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_173 :
    m9t08_03a_evBoxOk 4 ⟨3593, 3597, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_174 :
    m9t08_03a_evBoxOk 4 ⟨3597, 3601, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_175 :
    m9t08_03a_evBoxOk 4 ⟨3601, 3605, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_176 :
    m9t08_03a_evBoxOk 4 ⟨3605, 3609, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_177 :
    m9t08_03a_evBoxOk 4 ⟨3609, 3613, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_178 :
    m9t08_03a_evBoxOk 4 ⟨3613, 3617, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_179 :
    m9t08_03a_evBoxOk 4 ⟨3617, 3621, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_180 :
    m9t08_03a_evBoxOk 4 ⟨3621, 3625, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_181 :
    m9t08_03a_evBoxOk 4 ⟨3625, 3629, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_182 :
    m9t08_03a_evBoxOk 4 ⟨3629, 3633, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_183 :
    m9t08_03a_evBoxOk 4 ⟨3633, 3637, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_184 :
    m9t08_03a_evBoxOk 4 ⟨3637, 3641, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_185 :
    m9t08_03a_evBoxOk 4 ⟨3641, 3645, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_186 :
    m9t08_03a_evBoxOk 4 ⟨3645, 3649, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_187 :
    m9t08_03a_evBoxOk 4 ⟨3649, 3653, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_188 :
    m9t08_03a_evBoxOk 4 ⟨3653, 3657, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_189 :
    m9t08_03a_evBoxOk 4 ⟨3657, 3661, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_190 :
    m9t08_03a_evBoxOk 4 ⟨3661, 3665, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_191 :
    m9t08_03a_evBoxOk 4 ⟨3665, 3669, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_192 :
    m9t08_03a_evBoxOk 4 ⟨3669, 3673, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_193 :
    m9t08_03a_evBoxOk 4 ⟨3673, 3677, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_194 :
    m9t08_03a_evBoxOk 4 ⟨3677, 3681, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_195 :
    m9t08_03a_evBoxOk 4 ⟨3681, 3685, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_196 :
    m9t08_03a_evBoxOk 4 ⟨3685, 3689, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_197 :
    m9t08_03a_evBoxOk 4 ⟨3689, 3693, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_198 :
    m9t08_03a_evBoxOk 4 ⟨3693, 3697, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_199 :
    m9t08_03a_evBoxOk 4 ⟨3697, 3701, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_200 :
    m9t08_03a_evBoxOk 4 ⟨3701, 3705, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_201 :
    m9t08_03a_evBoxOk 4 ⟨3705, 3709, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_202 :
    m9t08_03a_evBoxOk 4 ⟨3709, 3713, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_203 :
    m9t08_03a_evBoxOk 4 ⟨3713, 3717, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_204 :
    m9t08_03a_evBoxOk 4 ⟨3717, 3721, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_205 :
    m9t08_03a_evBoxOk 4 ⟨3721, 3725, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_206 :
    m9t08_03a_evBoxOk 4 ⟨3725, 3729, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_207 :
    m9t08_03a_evBoxOk 4 ⟨3729, 3733, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_208 :
    m9t08_03a_evBoxOk 4 ⟨3733, 3737, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_209 :
    m9t08_03a_evBoxOk 4 ⟨3737, 3741, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_210 :
    m9t08_03a_evBoxOk 4 ⟨3741, 3745, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_211 :
    m9t08_03a_evBoxOk 4 ⟨3745, 3749, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_212 :
    m9t08_03a_evBoxOk 4 ⟨3749, 3753, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_213 :
    m9t08_03a_evBoxOk 4 ⟨3753, 3757, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_214 :
    m9t08_03a_evBoxOk 4 ⟨3757, 3761, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_215 :
    m9t08_03a_evBoxOk 4 ⟨3761, 3765, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_216 :
    m9t08_03a_evBoxOk 4 ⟨3765, 3769, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_217 :
    m9t08_03a_evBoxOk 4 ⟨3769, 3773, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_218 :
    m9t08_03a_evBoxOk 4 ⟨3773, 3777, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_219 :
    m9t08_03a_evBoxOk 4 ⟨3777, 3781, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_220 :
    m9t08_03a_evBoxOk 4 ⟨3781, 3785, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_221 :
    m9t08_03a_evBoxOk 4 ⟨3785, 3789, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_222 :
    m9t08_03a_evBoxOk 4 ⟨3789, 3793, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_223 :
    m9t08_03a_evBoxOk 4 ⟨3793, 3797, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_224 :
    m9t08_03a_evBoxOk 4 ⟨3797, 3801, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_225 :
    m9t08_03a_evBoxOk 4 ⟨3801, 3805, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_226 :
    m9t08_03a_evBoxOk 4 ⟨3805, 3809, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_227 :
    m9t08_03a_evBoxOk 4 ⟨3809, 3813, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_228 :
    m9t08_03a_evBoxOk 4 ⟨3813, 3817, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_229 :
    m9t08_03a_evBoxOk 4 ⟨3817, 3821, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_230 :
    m9t08_03a_evBoxOk 4 ⟨3821, 3825, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_231 :
    m9t08_03a_evBoxOk 4 ⟨3825, 3829, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_232 :
    m9t08_03a_evBoxOk 4 ⟨3829, 3833, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_233 :
    m9t08_03a_evBoxOk 4 ⟨3833, 3837, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_234 :
    m9t08_03a_evBoxOk 4 ⟨3837, 3841, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_235 :
    m9t08_03a_evBoxOk 4 ⟨3841, 3845, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_236 :
    m9t08_03a_evBoxOk 4 ⟨3845, 3849, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_237 :
    m9t08_03a_evBoxOk 4 ⟨3849, 3853, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_238 :
    m9t08_03a_evBoxOk 4 ⟨3853, 3857, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_239 :
    m9t08_03a_evBoxOk 4 ⟨3857, 3861, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_240 :
    m9t08_03a_evBoxOk 4 ⟨3861, 3865, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_241 :
    m9t08_03a_evBoxOk 4 ⟨3865, 3869, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_242 :
    m9t08_03a_evBoxOk 4 ⟨3869, 3873, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_243 :
    m9t08_03a_evBoxOk 4 ⟨3873, 3877, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_244 :
    m9t08_03a_evBoxOk 4 ⟨3877, 3881, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_245 :
    m9t08_03a_evBoxOk 4 ⟨3881, 3885, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_246 :
    m9t08_03a_evBoxOk 4 ⟨3885, 3889, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_247 :
    m9t08_03a_evBoxOk 4 ⟨3889, 3893, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_248 :
    m9t08_03a_evBoxOk 4 ⟨3893, 3897, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_249 :
    m9t08_03a_evBoxOk 4 ⟨3897, 3901, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_250 :
    m9t08_03a_evBoxOk 4 ⟨3901, 3905, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_251 :
    m9t08_03a_evBoxOk 4 ⟨3905, 3909, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_252 :
    m9t08_03a_evBoxOk 4 ⟨3909, 3913, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_253 :
    m9t08_03a_evBoxOk 4 ⟨3913, 3917, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_254 :
    m9t08_03a_evBoxOk 4 ⟨3917, 3921, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_255 :
    m9t08_03a_evBoxOk 4 ⟨3921, 3925, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_256 :
    m9t08_03a_evBoxOk 4 ⟨3925, 3929, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_257 :
    m9t08_03a_evBoxOk 4 ⟨3929, 3933, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_258 :
    m9t08_03a_evBoxOk 4 ⟨3933, 3937, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_259 :
    m9t08_03a_evBoxOk 4 ⟨3937, 3941, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_260 :
    m9t08_03a_evBoxOk 4 ⟨3941, 3945, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_261 :
    m9t08_03a_evBoxOk 4 ⟨3945, 3949, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_262 :
    m9t08_03a_evBoxOk 4 ⟨3949, 3953, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_263 :
    m9t08_03a_evBoxOk 4 ⟨3953, 3957, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_264 :
    m9t08_03a_evBoxOk 4 ⟨3957, 3961, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_265 :
    m9t08_03a_evBoxOk 4 ⟨3961, 3965, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_266 :
    m9t08_03a_evBoxOk 4 ⟨3965, 3969, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_267 :
    m9t08_03a_evBoxOk 4 ⟨3969, 3973, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_268 :
    m9t08_03a_evBoxOk 4 ⟨3973, 3977, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_269 :
    m9t08_03a_evBoxOk 4 ⟨3977, 3981, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_270 :
    m9t08_03a_evBoxOk 4 ⟨3981, 3985, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_271 :
    m9t08_03a_evBoxOk 4 ⟨3985, 3989, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_272 :
    m9t08_03a_evBoxOk 4 ⟨3989, 3993, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_273 :
    m9t08_03a_evBoxOk 4 ⟨3993, 3997, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_274 :
    m9t08_03a_evBoxOk 4 ⟨3997, 4001, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_275 :
    m9t08_03a_evBoxOk 4 ⟨4001, 4005, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_276 :
    m9t08_03a_evBoxOk 4 ⟨4005, 4009, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_277 :
    m9t08_03a_evBoxOk 4 ⟨4009, 4013, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_278 :
    m9t08_03a_evBoxOk 4 ⟨4013, 4017, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_279 :
    m9t08_03a_evBoxOk 4 ⟨4017, 4021, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_280 :
    m9t08_03a_evBoxOk 4 ⟨4021, 4025, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_281 :
    m9t08_03a_evBoxOk 4 ⟨4025, 4029, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_282 :
    m9t08_03a_evBoxOk 4 ⟨4029, 4033, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_283 :
    m9t08_03a_evBoxOk 4 ⟨4033, 4037, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_284 :
    m9t08_03a_evBoxOk 4 ⟨4037, 4041, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_285 :
    m9t08_03a_evBoxOk 4 ⟨4041, 4045, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_286 :
    m9t08_03a_evBoxOk 4 ⟨4045, 4049, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_287 :
    m9t08_03a_evBoxOk 4 ⟨4049, 4053, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_288 :
    m9t08_03a_evBoxOk 4 ⟨4053, 4057, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_289 :
    m9t08_03a_evBoxOk 4 ⟨4057, 4061, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_290 :
    m9t08_03a_evBoxOk 4 ⟨4061, 4065, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_291 :
    m9t08_03a_evBoxOk 4 ⟨4065, 4069, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_292 :
    m9t08_03a_evBoxOk 4 ⟨4069, 4077, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_293 :
    m9t08_03a_evBoxOk 4 ⟨4077, 4085, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_294 :
    m9t08_03a_evBoxOk 4 ⟨4085, 4093, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_295 :
    m9t08_03a_evBoxOk 4 ⟨4093, 4101, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_296 :
    m9t08_03a_evBoxOk 4 ⟨4101, 4109, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_297 :
    m9t08_03a_evBoxOk 4 ⟨4109, 4117, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_298 :
    m9t08_03a_evBoxOk 4 ⟨4117, 4125, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_299 :
    m9t08_03a_evBoxOk 4 ⟨4125, 4133, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_300 :
    m9t08_03a_evBoxOk 4 ⟨4133, 4141, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_301 :
    m9t08_03a_evBoxOk 4 ⟨4141, 4149, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_302 :
    m9t08_03a_evBoxOk 4 ⟨4149, 4157, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_303 :
    m9t08_03a_evBoxOk 4 ⟨4157, 4165, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_304 :
    m9t08_03a_evBoxOk 4 ⟨4165, 4173, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_305 :
    m9t08_03a_evBoxOk 4 ⟨4173, 4181, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_306 :
    m9t08_03a_evBoxOk 4 ⟨4181, 4189, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_307 :
    m9t08_03a_evBoxOk 4 ⟨4189, 4197, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_308 :
    m9t08_03a_evBoxOk 4 ⟨4197, 4205, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_309 :
    m9t08_03a_evBoxOk 4 ⟨4205, 4213, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_310 :
    m9t08_03a_evBoxOk 4 ⟨4213, 4221, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_311 :
    m9t08_03a_evBoxOk 4 ⟨4221, 4229, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_312 :
    m9t08_03a_evBoxOk 4 ⟨4229, 4237, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_313 :
    m9t08_03a_evBoxOk 4 ⟨4237, 4245, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_314 :
    m9t08_03a_evBoxOk 4 ⟨4245, 4253, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_315 :
    m9t08_03a_evBoxOk 4 ⟨4253, 4261, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_316 :
    m9t08_03a_evBoxOk 4 ⟨4261, 4269, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_317 :
    m9t08_03a_evBoxOk 4 ⟨4269, 4277, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_318 :
    m9t08_03a_evBoxOk 4 ⟨4277, 4285, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_319 :
    m9t08_03a_evBoxOk 4 ⟨4285, 4293, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_320 :
    m9t08_03a_evBoxOk 4 ⟨4293, 4301, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_321 :
    m9t08_03a_evBoxOk 4 ⟨4301, 4309, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_322 :
    m9t08_03a_evBoxOk 4 ⟨4309, 4317, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_323 :
    m9t08_03a_evBoxOk 4 ⟨4317, 4325, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_324 :
    m9t08_03a_evBoxOk 4 ⟨4325, 4333, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_325 :
    m9t08_03a_evBoxOk 4 ⟨4333, 4341, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_326 :
    m9t08_03a_evBoxOk 4 ⟨4341, 4349, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_327 :
    m9t08_03a_evBoxOk 4 ⟨4349, 4365, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_328 :
    m9t08_03a_evBoxOk 4 ⟨4365, 4381, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_329 :
    m9t08_03a_evBoxOk 4 ⟨4381, 4397, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_330 :
    m9t08_03a_evBoxOk 4 ⟨4397, 4413, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_331 :
    m9t08_03a_evBoxOk 4 ⟨4413, 4429, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_332 :
    m9t08_03a_evBoxOk 4 ⟨4429, 4445, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_333 :
    m9t08_03a_evBoxOk 4 ⟨4445, 4461, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_334 :
    m9t08_03a_evBoxOk 4 ⟨4461, 4477, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_335 :
    m9t08_03a_evBoxOk 4 ⟨4477, 4493, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_336 :
    m9t08_03a_evBoxOk 4 ⟨4493, 4509, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_337 :
    m9t08_03a_evBoxOk 4 ⟨4509, 4525, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_338 :
    m9t08_03a_evBoxOk 4 ⟨4525, 4541, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_339 :
    m9t08_03a_evBoxOk 4 ⟨4541, 4557, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_340 :
    m9t08_03a_evBoxOk 4 ⟨4557, 4573, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_341 :
    m9t08_03a_evBoxOk 4 ⟨4573, 4589, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_342 :
    m9t08_03a_evBoxOk 4 ⟨4589, 4605, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_343 :
    m9t08_03a_evBoxOk 4 ⟨4605, 4621, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_344 :
    m9t08_03a_evBoxOk 4 ⟨4621, 4637, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_345 :
    m9t08_03a_evBoxOk 4 ⟨4637, 4653, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_346 :
    m9t08_03a_evBoxOk 4 ⟨4653, 4669, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_347 :
    m9t08_03a_evBoxOk 4 ⟨4669, 4685, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_348 :
    m9t08_03a_evBoxOk 4 ⟨4685, 4701, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_349 :
    m9t08_03a_evBoxOk 4 ⟨4701, 4717, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_350 :
    m9t08_03a_evBoxOk 4 ⟨4717, 4733, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_351 :
    m9t08_03a_evBoxOk 4 ⟨4733, 4749, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_352 :
    m9t08_03a_evBoxOk 4 ⟨4749, 4765, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_353 :
    m9t08_03a_evBoxOk 4 ⟨4765, 4781, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_354 :
    m9t08_03a_evBoxOk 4 ⟨4781, 4797, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_355 :
    m9t08_03a_evBoxOk 4 ⟨4797, 4813, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_356 :
    m9t08_03a_evBoxOk 4 ⟨4813, 4829, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_357 :
    m9t08_03a_evBoxOk 4 ⟨4829, 4845, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_358 :
    m9t08_03a_evBoxOk 4 ⟨4845, 4861, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_359 :
    m9t08_03a_evBoxOk 4 ⟨4861, 4877, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_360 :
    m9t08_03a_evBoxOk 4 ⟨4877, 4893, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_361 :
    m9t08_03a_evBoxOk 4 ⟨4893, 4909, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_362 :
    m9t08_03a_evBoxOk 4 ⟨4909, 4925, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_363 :
    m9t08_03a_evBoxOk 4 ⟨4925, 4941, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_364 :
    m9t08_03a_evBoxOk 4 ⟨4941, 4957, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_365 :
    m9t08_03a_evBoxOk 4 ⟨4957, 4973, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_366 :
    m9t08_03a_evBoxOk 4 ⟨4973, 4989, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_367 :
    m9t08_03a_evBoxOk 4 ⟨4989, 5005, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_368 :
    m9t08_03a_evBoxOk 4 ⟨5005, 5021, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_369 :
    m9t08_03a_evBoxOk 4 ⟨5021, 5037, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_370 :
    m9t08_03a_evBoxOk 4 ⟨5037, 5053, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_371 :
    m9t08_03a_evBoxOk 4 ⟨5053, 5069, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_372 :
    m9t08_03a_evBoxOk 4 ⟨5069, 5085, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_373 :
    m9t08_03a_evBoxOk 4 ⟨5085, 5101, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_374 :
    m9t08_03a_evBoxOk 4 ⟨5101, 5117, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_375 :
    m9t08_03a_evBoxOk 4 ⟨5117, 5133, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_376 :
    m9t08_03a_evBoxOk 4 ⟨5133, 5149, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_377 :
    m9t08_03a_evBoxOk 4 ⟨5149, 5165, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_378 :
    m9t08_03a_evBoxOk 4 ⟨5165, 5181, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_379 :
    m9t08_03a_evBoxOk 4 ⟨5181, 5197, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_380 :
    m9t08_03a_evBoxOk 4 ⟨5197, 5213, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_381 :
    m9t08_03a_evBoxOk 4 ⟨5213, 5229, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_382 :
    m9t08_03a_evBoxOk 4 ⟨5229, 5245, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_383 :
    m9t08_03a_evBoxOk 4 ⟨5245, 5261, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_384 :
    m9t08_03a_evBoxOk 4 ⟨5261, 5277, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_385 :
    m9t08_03a_evBoxOk 4 ⟨5277, 5293, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_386 :
    m9t08_03a_evBoxOk 4 ⟨5293, 5309, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_387 :
    m9t08_03a_evBoxOk 4 ⟨5309, 5325, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_388 :
    m9t08_03a_evBoxOk 4 ⟨5325, 5341, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_389 :
    m9t08_03a_evBoxOk 4 ⟨5341, 5357, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_390 :
    m9t08_03a_evBoxOk 4 ⟨5357, 5373, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_391 :
    m9t08_03a_evBoxOk 4 ⟨5373, 5389, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_392 :
    m9t08_03a_evBoxOk 4 ⟨5389, 5405, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_393 :
    m9t08_03a_evBoxOk 4 ⟨5405, 5421, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_394 :
    m9t08_03a_evBoxOk 4 ⟨5421, 5437, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_395 :
    m9t08_03a_evBoxOk 4 ⟨5437, 5453, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_396 :
    m9t08_03a_evBoxOk 4 ⟨5453, 5469, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_397 :
    m9t08_03a_evBoxOk 4 ⟨5469, 5485, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_398 :
    m9t08_03a_evBoxOk 4 ⟨5485, 5501, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_399 :
    m9t08_03a_evBoxOk 4 ⟨5501, 5517, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_400 :
    m9t08_03a_evBoxOk 4 ⟨5517, 5533, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_401 :
    m9t08_03a_evBoxOk 4 ⟨5533, 5549, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_402 :
    m9t08_03a_evBoxOk 4 ⟨5549, 5565, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_403 :
    m9t08_03a_evBoxOk 4 ⟨5565, 5581, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_404 :
    m9t08_03a_evBoxOk 4 ⟨5581, 5597, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_405 :
    m9t08_03a_evBoxOk 4 ⟨5597, 5613, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_406 :
    m9t08_03a_evBoxOk 4 ⟨5613, 5629, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_407 :
    m9t08_03a_evBoxOk 4 ⟨5629, 5645, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_408 :
    m9t08_03a_evBoxOk 4 ⟨5645, 5661, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_409 :
    m9t08_03a_evBoxOk 4 ⟨5661, 5677, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_410 :
    m9t08_03a_evBoxOk 4 ⟨5677, 5693, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_411 :
    m9t08_03a_evBoxOk 4 ⟨5693, 5709, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_412 :
    m9t08_03a_evBoxOk 4 ⟨5709, 5725, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_413 :
    m9t08_03a_evBoxOk 4 ⟨5725, 5741, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_414 :
    m9t08_03a_evBoxOk 4 ⟨5741, 5757, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_415 :
    m9t08_03a_evBoxOk 4 ⟨5757, 5773, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_416 :
    m9t08_03a_evBoxOk 4 ⟨5773, 5789, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_417 :
    m9t08_03a_evBoxOk 4 ⟨5789, 5805, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_418 :
    m9t08_03a_evBoxOk 4 ⟨5805, 5821, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_419 :
    m9t08_03a_evBoxOk 4 ⟨5821, 5837, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_420 :
    m9t08_03a_evBoxOk 4 ⟨5837, 5853, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_421 :
    m9t08_03a_evBoxOk 4 ⟨5853, 5869, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_422 :
    m9t08_03a_evBoxOk 4 ⟨5869, 5901, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_423 :
    m9t08_03a_evBoxOk 4 ⟨5901, 5933, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_424 :
    m9t08_03a_evBoxOk 4 ⟨5933, 5965, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_425 :
    m9t08_03a_evBoxOk 4 ⟨5965, 5997, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_426 :
    m9t08_03a_evBoxOk 4 ⟨5997, 6029, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_427 :
    m9t08_03a_evBoxOk 4 ⟨6029, 6061, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_428 :
    m9t08_03a_evBoxOk 4 ⟨6061, 6093, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_429 :
    m9t08_03a_evBoxOk 4 ⟨6093, 6125, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_430 :
    m9t08_03a_evBoxOk 4 ⟨6125, 6157, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_431 :
    m9t08_03a_evBoxOk 4 ⟨6157, 6189, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_432 :
    m9t08_03a_evBoxOk 4 ⟨6189, 6221, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_433 :
    m9t08_03a_evBoxOk 4 ⟨6221, 6253, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_434 :
    m9t08_03a_evBoxOk 4 ⟨6253, 6285, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_435 :
    m9t08_03a_evBoxOk 4 ⟨6285, 6317, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_436 :
    m9t08_03a_evBoxOk 4 ⟨6317, 6349, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_437 :
    m9t08_03a_evBoxOk 4 ⟨6349, 6381, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_438 :
    m9t08_03a_evBoxOk 4 ⟨6381, 6413, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_439 :
    m9t08_03a_evBoxOk 4 ⟨6413, 6445, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_440 :
    m9t08_03a_evBoxOk 4 ⟨6445, 6477, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_441 :
    m9t08_03a_evBoxOk 4 ⟨6477, 6509, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_442 :
    m9t08_03a_evBoxOk 4 ⟨6509, 6541, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_443 :
    m9t08_03a_evBoxOk 4 ⟨6541, 6573, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_444 :
    m9t08_03a_evBoxOk 4 ⟨6573, 6605, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_445 :
    m9t08_03a_evBoxOk 4 ⟨6605, 6637, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_446 :
    m9t08_03a_evBoxOk 4 ⟨6637, 6701, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_447 :
    m9t08_03a_evBoxOk 4 ⟨6701, 6765, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_448 :
    m9t08_03a_evBoxOk 4 ⟨6765, 6829, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_449 :
    m9t08_03a_evBoxOk 4 ⟨6829, 6893, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_450 :
    m9t08_03a_evBoxOk 4 ⟨6893, 6957, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_451 :
    m9t08_03a_evBoxOk 4 ⟨6957, 7021, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_452 :
    m9t08_03a_evBoxOk 4 ⟨7021, 7085, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_453 :
    m9t08_03a_evBoxOk 4 ⟨7085, 7149, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_454 :
    m9t08_03a_evBoxOk 4 ⟨7149, 7213, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_455 :
    m9t08_03a_evBoxOk 4 ⟨7213, 7277, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_456 :
    m9t08_03a_evBoxOk 4 ⟨7277, 7341, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_457 :
    m9t08_03a_evBoxOk 4 ⟨7341, 7405, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_458 :
    m9t08_03a_evBoxOk 4 ⟨7405, 7469, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_459 :
    m9t08_03a_evBoxOk 4 ⟨7469, 7533, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_460 :
    m9t08_03a_evBoxOk 4 ⟨7533, 7597, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_461 :
    m9t08_03a_evBoxOk 4 ⟨7597, 7661, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_462 :
    m9t08_03a_evBoxOk 4 ⟨7661, 7725, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_463 :
    m9t08_03a_evBoxOk 4 ⟨7725, 7789, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_464 :
    m9t08_03a_evBoxOk 4 ⟨7789, 7917, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_465 :
    m9t08_03a_evBoxOk 4 ⟨7917, 8045, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_466 :
    m9t08_03a_evBoxOk 4 ⟨8045, 8173, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_467 :
    m9t08_03a_evBoxOk 4 ⟨8173, 8301, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_468 :
    m9t08_03a_evBoxOk 4 ⟨8301, 8429, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_469 :
    m9t08_03a_evBoxOk 4 ⟨8429, 8557, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_470 :
    m9t08_03a_evBoxOk 4 ⟨8557, 8685, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_471 :
    m9t08_03a_evBoxOk 4 ⟨8685, 8813, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_472 :
    m9t08_03a_evBoxOk 4 ⟨8813, 8941, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_473 :
    m9t08_03a_evBoxOk 4 ⟨8941, 9069, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_474 :
    m9t08_03a_evBoxOk 4 ⟨9069, 9197, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_475 :
    m9t08_03a_evBoxOk 4 ⟨9197, 9325, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_476 :
    m9t08_03a_evBoxOk 4 ⟨9325, 9453, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_477 :
    m9t08_03a_evBoxOk 4 ⟨9453, 9581, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_478 :
    m9t08_03a_evBoxOk 4 ⟨9581, 9709, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_479 :
    m9t08_03a_evBoxOk 4 ⟨9709, 9965, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_480 :
    m9t08_03a_evBoxOk 4 ⟨9965, 10221, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_481 :
    m9t08_03a_evBoxOk 4 ⟨10221, 10477, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_482 :
    m9t08_03a_evBoxOk 4 ⟨10477, 10733, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_483 :
    m9t08_03a_evBoxOk 4 ⟨10733, 10989, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_484 :
    m9t08_03a_evBoxOk 4 ⟨10989, 11245, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_485 :
    m9t08_03a_evBoxOk 4 ⟨11245, 11501, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_486 :
    m9t08_03a_evBoxOk 4 ⟨11501, 11757, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_487 :
    m9t08_03a_evBoxOk 4 ⟨11757, 12013, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_488 :
    m9t08_03a_evBoxOk 4 ⟨12013, 12269, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_489 :
    m9t08_03a_evBoxOk 4 ⟨12269, 12525, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_490 :
    m9t08_03a_evBoxOk 4 ⟨12525, 12781, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_491 :
    m9t08_03a_evBoxOk 4 ⟨12781, 13037, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_492 :
    m9t08_03a_evBoxOk 4 ⟨13037, 13549, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_493 :
    m9t08_03a_evBoxOk 4 ⟨13549, 14061, 512, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_494 :
    m9t08_03a_evBoxOk 4 ⟨14061, 14573, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_495 :
    m9t08_03a_evBoxOk 4 ⟨14573, 15085, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_496 :
    m9t08_03a_evBoxOk 4 ⟨15085, 15597, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_497 :
    m9t08_03a_evBoxOk 4 ⟨15597, 16109, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_498 :
    m9t08_03a_evBoxOk 4 ⟨16109, 16621, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_499 :
    m9t08_03a_evBoxOk 4 ⟨16621, 17133, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_500 :
    m9t08_03a_evBoxOk 4 ⟨17133, 17645, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_501 :
    m9t08_03a_evBoxOk 4 ⟨17645, 18157, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_502 :
    m9t08_03a_evBoxOk 4 ⟨18157, 18669, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_503 :
    m9t08_03a_evBoxOk 4 ⟨18669, 19181, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_504 :
    m9t08_03a_evBoxOk 4 ⟨19181, 19693, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_505 :
    m9t08_03a_evBoxOk 4 ⟨19693, 20205, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_506 :
    m9t08_03a_evBoxOk 4 ⟨20205, 20717, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_507 :
    m9t08_03a_evBoxOk 4 ⟨20717, 21229, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_508 :
    m9t08_03a_evBoxOk 4 ⟨21229, 22253, 512, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_509 :
    m9t08_03a_evBoxOk 4 ⟨22253, 23277, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_510 :
    m9t08_03a_evBoxOk 4 ⟨23277, 24301, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_511 :
    m9t08_03a_evBoxOk 4 ⟨24301, 25325, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_512 :
    m9t08_03a_evBoxOk 4 ⟨25325, 26349, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_513 :
    m9t08_03a_evBoxOk 4 ⟨26349, 27373, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_514 :
    m9t08_03a_evBoxOk 4 ⟨27373, 28397, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_515 :
    m9t08_03a_evBoxOk 4 ⟨28397, 29421, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_516 :
    m9t08_03a_evBoxOk 4 ⟨29421, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_03a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      2741 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      5 1 (m9t08_03a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_59 <|
  hr
private theorem m9t08_03a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      3185 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      2741 512 (m9t08_03a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_119 <|
  hr
private theorem m9t08_03a_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      3621 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      3185 512 (m9t08_03a_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_179 <|
  hr
private theorem m9t08_03a_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      3861 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      3621 512 (m9t08_03a_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_239 <|
  hr
private theorem m9t08_03a_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      4133 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      3861 512 (m9t08_03a_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_299 <|
  hr
private theorem m9t08_03a_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      4877 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      4133 512 (m9t08_03a_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_359 <|
  hr
private theorem m9t08_03a_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      5837 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      4877 512 (m9t08_03a_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_419 <|
  hr
private theorem m9t08_03a_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      9965 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      5837 512 (m9t08_03a_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_479 <|
  hr
private theorem m9t08_03a_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      9965 512 m9t08_03a_ev4_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_03a_ev4_516 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t08_03a_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_03a_m11 m9t08_03a_m12 m9t08_03a_m22
      m9t08_03a_m11Col m9t08_03a_m12Col m9t08_03a_m22Col
      m9t08_03a_hsI m9t08_03a_hσI m9t08_03a_heI
      4 60 1
      5 1 m9t08_03a_ev4_boxes = true :=
  m9t08_03a_ev4_ok_s0 <|
  m9t08_03a_ev4_ok_s1 <|
  m9t08_03a_ev4_ok_s2 <|
  m9t08_03a_ev4_ok_s3 <|
  m9t08_03a_ev4_ok_s4 <|
  m9t08_03a_ev4_ok_s5 <|
  m9t08_03a_ev4_ok_s6 <|
  m9t08_03a_ev4_ok_s7 <|
  m9t08_03a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
