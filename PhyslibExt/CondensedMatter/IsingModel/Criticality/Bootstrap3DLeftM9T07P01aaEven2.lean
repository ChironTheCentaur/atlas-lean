/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P01aaCore

/-!
# Mixed Even Chunk 2 for `[0.515,0.51525]x[1.397,1.3975]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9t07p_01aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_01aa_ev4_0 :
    m9t07p_01aa_evBoxOk 4 ⟨2560, 2561, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_1 :
    m9t07p_01aa_evBoxOk 4 ⟨2561, 2563, 512, 26, 10, 2⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_2 :
    m9t07p_01aa_evBoxOk 4 ⟨2563, 2565, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_3 :
    m9t07p_01aa_evBoxOk 4 ⟨2565, 2567, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_4 :
    m9t07p_01aa_evBoxOk 4 ⟨2567, 2569, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_5 :
    m9t07p_01aa_evBoxOk 4 ⟨2569, 2571, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_6 :
    m9t07p_01aa_evBoxOk 4 ⟨2571, 2573, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_7 :
    m9t07p_01aa_evBoxOk 4 ⟨2573, 2575, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_8 :
    m9t07p_01aa_evBoxOk 4 ⟨2575, 2577, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_9 :
    m9t07p_01aa_evBoxOk 4 ⟨2577, 2579, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_10 :
    m9t07p_01aa_evBoxOk 4 ⟨2579, 2581, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_11 :
    m9t07p_01aa_evBoxOk 4 ⟨2581, 2583, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_12 :
    m9t07p_01aa_evBoxOk 4 ⟨2583, 2585, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_13 :
    m9t07p_01aa_evBoxOk 4 ⟨2585, 2587, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_14 :
    m9t07p_01aa_evBoxOk 4 ⟨2587, 2589, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_15 :
    m9t07p_01aa_evBoxOk 4 ⟨2589, 2591, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_16 :
    m9t07p_01aa_evBoxOk 4 ⟨2591, 2593, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_17 :
    m9t07p_01aa_evBoxOk 4 ⟨2593, 2595, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_18 :
    m9t07p_01aa_evBoxOk 4 ⟨2595, 2597, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_19 :
    m9t07p_01aa_evBoxOk 4 ⟨2597, 2599, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_20 :
    m9t07p_01aa_evBoxOk 4 ⟨2599, 2601, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_21 :
    m9t07p_01aa_evBoxOk 4 ⟨2601, 2605, 512, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_22 :
    m9t07p_01aa_evBoxOk 4 ⟨2605, 2609, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_23 :
    m9t07p_01aa_evBoxOk 4 ⟨2609, 2613, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_24 :
    m9t07p_01aa_evBoxOk 4 ⟨2613, 2617, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_25 :
    m9t07p_01aa_evBoxOk 4 ⟨2617, 2621, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_26 :
    m9t07p_01aa_evBoxOk 4 ⟨2621, 2625, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_27 :
    m9t07p_01aa_evBoxOk 4 ⟨2625, 2629, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_28 :
    m9t07p_01aa_evBoxOk 4 ⟨2629, 2633, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_29 :
    m9t07p_01aa_evBoxOk 4 ⟨2633, 2637, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_30 :
    m9t07p_01aa_evBoxOk 4 ⟨2637, 2641, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_31 :
    m9t07p_01aa_evBoxOk 4 ⟨2641, 2645, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_32 :
    m9t07p_01aa_evBoxOk 4 ⟨2645, 2649, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_33 :
    m9t07p_01aa_evBoxOk 4 ⟨2649, 2653, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_34 :
    m9t07p_01aa_evBoxOk 4 ⟨2653, 2657, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_35 :
    m9t07p_01aa_evBoxOk 4 ⟨2657, 2661, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_36 :
    m9t07p_01aa_evBoxOk 4 ⟨2661, 2665, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_37 :
    m9t07p_01aa_evBoxOk 4 ⟨2665, 2669, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_38 :
    m9t07p_01aa_evBoxOk 4 ⟨2669, 2673, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_39 :
    m9t07p_01aa_evBoxOk 4 ⟨2673, 2677, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_40 :
    m9t07p_01aa_evBoxOk 4 ⟨2677, 2681, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_41 :
    m9t07p_01aa_evBoxOk 4 ⟨2681, 2685, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_42 :
    m9t07p_01aa_evBoxOk 4 ⟨2685, 2689, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_43 :
    m9t07p_01aa_evBoxOk 4 ⟨2689, 2693, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_44 :
    m9t07p_01aa_evBoxOk 4 ⟨2693, 2697, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_45 :
    m9t07p_01aa_evBoxOk 4 ⟨2697, 2701, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_46 :
    m9t07p_01aa_evBoxOk 4 ⟨2701, 2705, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_47 :
    m9t07p_01aa_evBoxOk 4 ⟨2705, 2709, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_48 :
    m9t07p_01aa_evBoxOk 4 ⟨2709, 2713, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_49 :
    m9t07p_01aa_evBoxOk 4 ⟨2713, 2717, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_50 :
    m9t07p_01aa_evBoxOk 4 ⟨2717, 2721, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_51 :
    m9t07p_01aa_evBoxOk 4 ⟨2721, 2725, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_52 :
    m9t07p_01aa_evBoxOk 4 ⟨2725, 2729, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_53 :
    m9t07p_01aa_evBoxOk 4 ⟨2729, 2733, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_54 :
    m9t07p_01aa_evBoxOk 4 ⟨2733, 2737, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_55 :
    m9t07p_01aa_evBoxOk 4 ⟨2737, 2741, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_56 :
    m9t07p_01aa_evBoxOk 4 ⟨2741, 2745, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_57 :
    m9t07p_01aa_evBoxOk 4 ⟨2745, 2749, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_58 :
    m9t07p_01aa_evBoxOk 4 ⟨2749, 2753, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_59 :
    m9t07p_01aa_evBoxOk 4 ⟨2753, 2757, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_60 :
    m9t07p_01aa_evBoxOk 4 ⟨2757, 2761, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_61 :
    m9t07p_01aa_evBoxOk 4 ⟨2761, 2765, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_62 :
    m9t07p_01aa_evBoxOk 4 ⟨2765, 2769, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_63 :
    m9t07p_01aa_evBoxOk 4 ⟨2769, 2773, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_64 :
    m9t07p_01aa_evBoxOk 4 ⟨2773, 2777, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_65 :
    m9t07p_01aa_evBoxOk 4 ⟨2777, 2785, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_66 :
    m9t07p_01aa_evBoxOk 4 ⟨2785, 2793, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_67 :
    m9t07p_01aa_evBoxOk 4 ⟨2793, 2801, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_68 :
    m9t07p_01aa_evBoxOk 4 ⟨2801, 2809, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_69 :
    m9t07p_01aa_evBoxOk 4 ⟨2809, 2817, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_70 :
    m9t07p_01aa_evBoxOk 4 ⟨2817, 2825, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_71 :
    m9t07p_01aa_evBoxOk 4 ⟨2825, 2833, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_72 :
    m9t07p_01aa_evBoxOk 4 ⟨2833, 2841, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_73 :
    m9t07p_01aa_evBoxOk 4 ⟨2841, 2849, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_74 :
    m9t07p_01aa_evBoxOk 4 ⟨2849, 2857, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_75 :
    m9t07p_01aa_evBoxOk 4 ⟨2857, 2865, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_76 :
    m9t07p_01aa_evBoxOk 4 ⟨2865, 2873, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_77 :
    m9t07p_01aa_evBoxOk 4 ⟨2873, 2881, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_78 :
    m9t07p_01aa_evBoxOk 4 ⟨2881, 2889, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_79 :
    m9t07p_01aa_evBoxOk 4 ⟨2889, 2897, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_80 :
    m9t07p_01aa_evBoxOk 4 ⟨2897, 2905, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_81 :
    m9t07p_01aa_evBoxOk 4 ⟨2905, 2913, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_82 :
    m9t07p_01aa_evBoxOk 4 ⟨2913, 2921, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_83 :
    m9t07p_01aa_evBoxOk 4 ⟨2921, 2929, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_84 :
    m9t07p_01aa_evBoxOk 4 ⟨2929, 2937, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_85 :
    m9t07p_01aa_evBoxOk 4 ⟨2937, 2945, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_86 :
    m9t07p_01aa_evBoxOk 4 ⟨2945, 2953, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_87 :
    m9t07p_01aa_evBoxOk 4 ⟨2953, 2961, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_88 :
    m9t07p_01aa_evBoxOk 4 ⟨2961, 2969, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_89 :
    m9t07p_01aa_evBoxOk 4 ⟨2969, 2977, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_90 :
    m9t07p_01aa_evBoxOk 4 ⟨2977, 2985, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_91 :
    m9t07p_01aa_evBoxOk 4 ⟨2985, 2993, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_92 :
    m9t07p_01aa_evBoxOk 4 ⟨2993, 3001, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_93 :
    m9t07p_01aa_evBoxOk 4 ⟨3001, 3009, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_94 :
    m9t07p_01aa_evBoxOk 4 ⟨3009, 3017, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_95 :
    m9t07p_01aa_evBoxOk 4 ⟨3017, 3025, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_96 :
    m9t07p_01aa_evBoxOk 4 ⟨3025, 3033, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_97 :
    m9t07p_01aa_evBoxOk 4 ⟨3033, 3041, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_98 :
    m9t07p_01aa_evBoxOk 4 ⟨3041, 3049, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_99 :
    m9t07p_01aa_evBoxOk 4 ⟨3049, 3057, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_100 :
    m9t07p_01aa_evBoxOk 4 ⟨3057, 3065, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_101 :
    m9t07p_01aa_evBoxOk 4 ⟨3065, 3073, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_102 :
    m9t07p_01aa_evBoxOk 4 ⟨3073, 3081, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_103 :
    m9t07p_01aa_evBoxOk 4 ⟨3081, 3089, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_104 :
    m9t07p_01aa_evBoxOk 4 ⟨3089, 3097, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_105 :
    m9t07p_01aa_evBoxOk 4 ⟨3097, 3105, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_106 :
    m9t07p_01aa_evBoxOk 4 ⟨3105, 3113, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_107 :
    m9t07p_01aa_evBoxOk 4 ⟨3113, 3121, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_108 :
    m9t07p_01aa_evBoxOk 4 ⟨3121, 3129, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_109 :
    m9t07p_01aa_evBoxOk 4 ⟨3129, 3137, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_110 :
    m9t07p_01aa_evBoxOk 4 ⟨3137, 3145, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_111 :
    m9t07p_01aa_evBoxOk 4 ⟨3145, 3153, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_112 :
    m9t07p_01aa_evBoxOk 4 ⟨3153, 3161, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_113 :
    m9t07p_01aa_evBoxOk 4 ⟨3161, 3169, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_114 :
    m9t07p_01aa_evBoxOk 4 ⟨3169, 3177, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_115 :
    m9t07p_01aa_evBoxOk 4 ⟨3177, 3185, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_116 :
    m9t07p_01aa_evBoxOk 4 ⟨3185, 3193, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_117 :
    m9t07p_01aa_evBoxOk 4 ⟨3193, 3201, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_118 :
    m9t07p_01aa_evBoxOk 4 ⟨3201, 3209, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_119 :
    m9t07p_01aa_evBoxOk 4 ⟨3209, 3217, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_120 :
    m9t07p_01aa_evBoxOk 4 ⟨3217, 3225, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_121 :
    m9t07p_01aa_evBoxOk 4 ⟨3225, 3233, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_122 :
    m9t07p_01aa_evBoxOk 4 ⟨3233, 3241, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_123 :
    m9t07p_01aa_evBoxOk 4 ⟨3241, 3249, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_124 :
    m9t07p_01aa_evBoxOk 4 ⟨3249, 3257, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_125 :
    m9t07p_01aa_evBoxOk 4 ⟨3257, 3265, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_126 :
    m9t07p_01aa_evBoxOk 4 ⟨3265, 3273, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_127 :
    m9t07p_01aa_evBoxOk 4 ⟨3273, 3281, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_128 :
    m9t07p_01aa_evBoxOk 4 ⟨3281, 3289, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_129 :
    m9t07p_01aa_evBoxOk 4 ⟨3289, 3297, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_130 :
    m9t07p_01aa_evBoxOk 4 ⟨3297, 3305, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_131 :
    m9t07p_01aa_evBoxOk 4 ⟨3305, 3313, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_132 :
    m9t07p_01aa_evBoxOk 4 ⟨3313, 3321, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_133 :
    m9t07p_01aa_evBoxOk 4 ⟨3321, 3329, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_134 :
    m9t07p_01aa_evBoxOk 4 ⟨3329, 3337, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_135 :
    m9t07p_01aa_evBoxOk 4 ⟨3337, 3345, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_136 :
    m9t07p_01aa_evBoxOk 4 ⟨3345, 3353, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_137 :
    m9t07p_01aa_evBoxOk 4 ⟨3353, 3361, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_138 :
    m9t07p_01aa_evBoxOk 4 ⟨3361, 3369, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_139 :
    m9t07p_01aa_evBoxOk 4 ⟨3369, 3377, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_140 :
    m9t07p_01aa_evBoxOk 4 ⟨3377, 3385, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_141 :
    m9t07p_01aa_evBoxOk 4 ⟨3385, 3393, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_142 :
    m9t07p_01aa_evBoxOk 4 ⟨3393, 3401, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_143 :
    m9t07p_01aa_evBoxOk 4 ⟨3401, 3409, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_144 :
    m9t07p_01aa_evBoxOk 4 ⟨3409, 3417, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_145 :
    m9t07p_01aa_evBoxOk 4 ⟨3417, 3425, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_146 :
    m9t07p_01aa_evBoxOk 4 ⟨3425, 3433, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_147 :
    m9t07p_01aa_evBoxOk 4 ⟨3433, 3441, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_148 :
    m9t07p_01aa_evBoxOk 4 ⟨3441, 3449, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_149 :
    m9t07p_01aa_evBoxOk 4 ⟨3449, 3457, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_150 :
    m9t07p_01aa_evBoxOk 4 ⟨3457, 3465, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_151 :
    m9t07p_01aa_evBoxOk 4 ⟨3465, 3473, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_152 :
    m9t07p_01aa_evBoxOk 4 ⟨3473, 3481, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_153 :
    m9t07p_01aa_evBoxOk 4 ⟨3481, 3489, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_154 :
    m9t07p_01aa_evBoxOk 4 ⟨3489, 3497, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_155 :
    m9t07p_01aa_evBoxOk 4 ⟨3497, 3505, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_156 :
    m9t07p_01aa_evBoxOk 4 ⟨3505, 3513, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_157 :
    m9t07p_01aa_evBoxOk 4 ⟨3513, 3521, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_158 :
    m9t07p_01aa_evBoxOk 4 ⟨3521, 3529, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_159 :
    m9t07p_01aa_evBoxOk 4 ⟨3529, 3537, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_160 :
    m9t07p_01aa_evBoxOk 4 ⟨3537, 3545, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_161 :
    m9t07p_01aa_evBoxOk 4 ⟨3545, 3553, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_162 :
    m9t07p_01aa_evBoxOk 4 ⟨3553, 3561, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_163 :
    m9t07p_01aa_evBoxOk 4 ⟨3561, 3569, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_164 :
    m9t07p_01aa_evBoxOk 4 ⟨3569, 3577, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_165 :
    m9t07p_01aa_evBoxOk 4 ⟨3577, 3585, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_166 :
    m9t07p_01aa_evBoxOk 4 ⟨3585, 3593, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_167 :
    m9t07p_01aa_evBoxOk 4 ⟨3593, 3601, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_168 :
    m9t07p_01aa_evBoxOk 4 ⟨3601, 3609, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_169 :
    m9t07p_01aa_evBoxOk 4 ⟨3609, 3617, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_170 :
    m9t07p_01aa_evBoxOk 4 ⟨3617, 3625, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_171 :
    m9t07p_01aa_evBoxOk 4 ⟨3625, 3633, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_172 :
    m9t07p_01aa_evBoxOk 4 ⟨3633, 3641, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_173 :
    m9t07p_01aa_evBoxOk 4 ⟨3641, 3649, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_174 :
    m9t07p_01aa_evBoxOk 4 ⟨3649, 3657, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_175 :
    m9t07p_01aa_evBoxOk 4 ⟨3657, 3665, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_176 :
    m9t07p_01aa_evBoxOk 4 ⟨3665, 3673, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_177 :
    m9t07p_01aa_evBoxOk 4 ⟨3673, 3681, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_178 :
    m9t07p_01aa_evBoxOk 4 ⟨3681, 3689, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_179 :
    m9t07p_01aa_evBoxOk 4 ⟨3689, 3697, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_180 :
    m9t07p_01aa_evBoxOk 4 ⟨3697, 3705, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_181 :
    m9t07p_01aa_evBoxOk 4 ⟨3705, 3713, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_182 :
    m9t07p_01aa_evBoxOk 4 ⟨3713, 3721, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_183 :
    m9t07p_01aa_evBoxOk 4 ⟨3721, 3725, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_184 :
    m9t07p_01aa_evBoxOk 4 ⟨3725, 3729, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_185 :
    m9t07p_01aa_evBoxOk 4 ⟨3729, 3733, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_186 :
    m9t07p_01aa_evBoxOk 4 ⟨3733, 3737, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_187 :
    m9t07p_01aa_evBoxOk 4 ⟨3737, 3741, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_188 :
    m9t07p_01aa_evBoxOk 4 ⟨3741, 3745, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_189 :
    m9t07p_01aa_evBoxOk 4 ⟨3745, 3749, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_190 :
    m9t07p_01aa_evBoxOk 4 ⟨3749, 3753, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_191 :
    m9t07p_01aa_evBoxOk 4 ⟨3753, 3757, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_192 :
    m9t07p_01aa_evBoxOk 4 ⟨3757, 3761, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_193 :
    m9t07p_01aa_evBoxOk 4 ⟨3761, 3765, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_194 :
    m9t07p_01aa_evBoxOk 4 ⟨3765, 3769, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_195 :
    m9t07p_01aa_evBoxOk 4 ⟨3769, 3773, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_196 :
    m9t07p_01aa_evBoxOk 4 ⟨3773, 3777, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_197 :
    m9t07p_01aa_evBoxOk 4 ⟨3777, 3781, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_198 :
    m9t07p_01aa_evBoxOk 4 ⟨3781, 3785, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_199 :
    m9t07p_01aa_evBoxOk 4 ⟨3785, 3789, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_200 :
    m9t07p_01aa_evBoxOk 4 ⟨3789, 3793, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_201 :
    m9t07p_01aa_evBoxOk 4 ⟨3793, 3797, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_202 :
    m9t07p_01aa_evBoxOk 4 ⟨3797, 3801, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_203 :
    m9t07p_01aa_evBoxOk 4 ⟨3801, 3805, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_204 :
    m9t07p_01aa_evBoxOk 4 ⟨3805, 3809, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_205 :
    m9t07p_01aa_evBoxOk 4 ⟨3809, 3813, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_206 :
    m9t07p_01aa_evBoxOk 4 ⟨3813, 3817, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_207 :
    m9t07p_01aa_evBoxOk 4 ⟨3817, 3821, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_208 :
    m9t07p_01aa_evBoxOk 4 ⟨3821, 3825, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_209 :
    m9t07p_01aa_evBoxOk 4 ⟨3825, 3829, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_210 :
    m9t07p_01aa_evBoxOk 4 ⟨3829, 3833, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_211 :
    m9t07p_01aa_evBoxOk 4 ⟨3833, 3837, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_212 :
    m9t07p_01aa_evBoxOk 4 ⟨3837, 3841, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_213 :
    m9t07p_01aa_evBoxOk 4 ⟨3841, 3845, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_214 :
    m9t07p_01aa_evBoxOk 4 ⟨3845, 3849, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_215 :
    m9t07p_01aa_evBoxOk 4 ⟨3849, 3853, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_216 :
    m9t07p_01aa_evBoxOk 4 ⟨3853, 3857, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_217 :
    m9t07p_01aa_evBoxOk 4 ⟨3857, 3861, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_218 :
    m9t07p_01aa_evBoxOk 4 ⟨3861, 3865, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_219 :
    m9t07p_01aa_evBoxOk 4 ⟨3865, 3869, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_220 :
    m9t07p_01aa_evBoxOk 4 ⟨3869, 3873, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_221 :
    m9t07p_01aa_evBoxOk 4 ⟨3873, 3877, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_222 :
    m9t07p_01aa_evBoxOk 4 ⟨3877, 3881, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_223 :
    m9t07p_01aa_evBoxOk 4 ⟨3881, 3885, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_224 :
    m9t07p_01aa_evBoxOk 4 ⟨3885, 3889, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_225 :
    m9t07p_01aa_evBoxOk 4 ⟨3889, 3893, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_226 :
    m9t07p_01aa_evBoxOk 4 ⟨3893, 3897, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_227 :
    m9t07p_01aa_evBoxOk 4 ⟨3897, 3901, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_228 :
    m9t07p_01aa_evBoxOk 4 ⟨3901, 3905, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_229 :
    m9t07p_01aa_evBoxOk 4 ⟨3905, 3909, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_230 :
    m9t07p_01aa_evBoxOk 4 ⟨3909, 3913, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_231 :
    m9t07p_01aa_evBoxOk 4 ⟨3913, 3917, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_232 :
    m9t07p_01aa_evBoxOk 4 ⟨3917, 3921, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_233 :
    m9t07p_01aa_evBoxOk 4 ⟨3921, 3925, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_234 :
    m9t07p_01aa_evBoxOk 4 ⟨3925, 3929, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_235 :
    m9t07p_01aa_evBoxOk 4 ⟨3929, 3933, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_236 :
    m9t07p_01aa_evBoxOk 4 ⟨3933, 3937, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_237 :
    m9t07p_01aa_evBoxOk 4 ⟨3937, 3941, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_238 :
    m9t07p_01aa_evBoxOk 4 ⟨3941, 3945, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_239 :
    m9t07p_01aa_evBoxOk 4 ⟨3945, 3949, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_240 :
    m9t07p_01aa_evBoxOk 4 ⟨3949, 3957, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_241 :
    m9t07p_01aa_evBoxOk 4 ⟨3957, 3965, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_242 :
    m9t07p_01aa_evBoxOk 4 ⟨3965, 3973, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_243 :
    m9t07p_01aa_evBoxOk 4 ⟨3973, 3981, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_244 :
    m9t07p_01aa_evBoxOk 4 ⟨3981, 3989, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_245 :
    m9t07p_01aa_evBoxOk 4 ⟨3989, 3997, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_246 :
    m9t07p_01aa_evBoxOk 4 ⟨3997, 4005, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_247 :
    m9t07p_01aa_evBoxOk 4 ⟨4005, 4013, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_248 :
    m9t07p_01aa_evBoxOk 4 ⟨4013, 4021, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_249 :
    m9t07p_01aa_evBoxOk 4 ⟨4021, 4029, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_250 :
    m9t07p_01aa_evBoxOk 4 ⟨4029, 4037, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_251 :
    m9t07p_01aa_evBoxOk 4 ⟨4037, 4045, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_252 :
    m9t07p_01aa_evBoxOk 4 ⟨4045, 4053, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_253 :
    m9t07p_01aa_evBoxOk 4 ⟨4053, 4061, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_254 :
    m9t07p_01aa_evBoxOk 4 ⟨4061, 4069, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_255 :
    m9t07p_01aa_evBoxOk 4 ⟨4069, 4077, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_256 :
    m9t07p_01aa_evBoxOk 4 ⟨4077, 4085, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_257 :
    m9t07p_01aa_evBoxOk 4 ⟨4085, 4093, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_258 :
    m9t07p_01aa_evBoxOk 4 ⟨4093, 4101, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_259 :
    m9t07p_01aa_evBoxOk 4 ⟨4101, 4109, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_260 :
    m9t07p_01aa_evBoxOk 4 ⟨4109, 4117, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_261 :
    m9t07p_01aa_evBoxOk 4 ⟨4117, 4125, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_262 :
    m9t07p_01aa_evBoxOk 4 ⟨4125, 4133, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_263 :
    m9t07p_01aa_evBoxOk 4 ⟨4133, 4141, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_264 :
    m9t07p_01aa_evBoxOk 4 ⟨4141, 4149, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_265 :
    m9t07p_01aa_evBoxOk 4 ⟨4149, 4157, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_266 :
    m9t07p_01aa_evBoxOk 4 ⟨4157, 4165, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_267 :
    m9t07p_01aa_evBoxOk 4 ⟨4165, 4173, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_268 :
    m9t07p_01aa_evBoxOk 4 ⟨4173, 4181, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_269 :
    m9t07p_01aa_evBoxOk 4 ⟨4181, 4189, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_270 :
    m9t07p_01aa_evBoxOk 4 ⟨4189, 4197, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_271 :
    m9t07p_01aa_evBoxOk 4 ⟨4197, 4205, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_272 :
    m9t07p_01aa_evBoxOk 4 ⟨4205, 4213, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_273 :
    m9t07p_01aa_evBoxOk 4 ⟨4213, 4221, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_274 :
    m9t07p_01aa_evBoxOk 4 ⟨4221, 4229, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_275 :
    m9t07p_01aa_evBoxOk 4 ⟨4229, 4237, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_276 :
    m9t07p_01aa_evBoxOk 4 ⟨4237, 4245, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_277 :
    m9t07p_01aa_evBoxOk 4 ⟨4245, 4253, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_278 :
    m9t07p_01aa_evBoxOk 4 ⟨4253, 4261, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_279 :
    m9t07p_01aa_evBoxOk 4 ⟨4261, 4269, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_280 :
    m9t07p_01aa_evBoxOk 4 ⟨4269, 4277, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_281 :
    m9t07p_01aa_evBoxOk 4 ⟨4277, 4285, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_282 :
    m9t07p_01aa_evBoxOk 4 ⟨4285, 4293, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_283 :
    m9t07p_01aa_evBoxOk 4 ⟨4293, 4301, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_284 :
    m9t07p_01aa_evBoxOk 4 ⟨4301, 4317, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_285 :
    m9t07p_01aa_evBoxOk 4 ⟨4317, 4333, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_286 :
    m9t07p_01aa_evBoxOk 4 ⟨4333, 4349, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_287 :
    m9t07p_01aa_evBoxOk 4 ⟨4349, 4365, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_288 :
    m9t07p_01aa_evBoxOk 4 ⟨4365, 4381, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_289 :
    m9t07p_01aa_evBoxOk 4 ⟨4381, 4397, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_290 :
    m9t07p_01aa_evBoxOk 4 ⟨4397, 4413, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_291 :
    m9t07p_01aa_evBoxOk 4 ⟨4413, 4429, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_292 :
    m9t07p_01aa_evBoxOk 4 ⟨4429, 4445, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_293 :
    m9t07p_01aa_evBoxOk 4 ⟨4445, 4461, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_294 :
    m9t07p_01aa_evBoxOk 4 ⟨4461, 4477, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_295 :
    m9t07p_01aa_evBoxOk 4 ⟨4477, 4493, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_296 :
    m9t07p_01aa_evBoxOk 4 ⟨4493, 4509, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_297 :
    m9t07p_01aa_evBoxOk 4 ⟨4509, 4525, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_298 :
    m9t07p_01aa_evBoxOk 4 ⟨4525, 4541, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_299 :
    m9t07p_01aa_evBoxOk 4 ⟨4541, 4557, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_300 :
    m9t07p_01aa_evBoxOk 4 ⟨4557, 4573, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_301 :
    m9t07p_01aa_evBoxOk 4 ⟨4573, 4589, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_302 :
    m9t07p_01aa_evBoxOk 4 ⟨4589, 4605, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_303 :
    m9t07p_01aa_evBoxOk 4 ⟨4605, 4621, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_304 :
    m9t07p_01aa_evBoxOk 4 ⟨4621, 4637, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_305 :
    m9t07p_01aa_evBoxOk 4 ⟨4637, 4653, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_306 :
    m9t07p_01aa_evBoxOk 4 ⟨4653, 4669, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_307 :
    m9t07p_01aa_evBoxOk 4 ⟨4669, 4685, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_308 :
    m9t07p_01aa_evBoxOk 4 ⟨4685, 4701, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_309 :
    m9t07p_01aa_evBoxOk 4 ⟨4701, 4717, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_310 :
    m9t07p_01aa_evBoxOk 4 ⟨4717, 4733, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_311 :
    m9t07p_01aa_evBoxOk 4 ⟨4733, 4749, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_312 :
    m9t07p_01aa_evBoxOk 4 ⟨4749, 4765, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_313 :
    m9t07p_01aa_evBoxOk 4 ⟨4765, 4781, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_314 :
    m9t07p_01aa_evBoxOk 4 ⟨4781, 4797, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_315 :
    m9t07p_01aa_evBoxOk 4 ⟨4797, 4813, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_316 :
    m9t07p_01aa_evBoxOk 4 ⟨4813, 4829, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_317 :
    m9t07p_01aa_evBoxOk 4 ⟨4829, 4845, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_318 :
    m9t07p_01aa_evBoxOk 4 ⟨4845, 4861, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_319 :
    m9t07p_01aa_evBoxOk 4 ⟨4861, 4877, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_320 :
    m9t07p_01aa_evBoxOk 4 ⟨4877, 4893, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_321 :
    m9t07p_01aa_evBoxOk 4 ⟨4893, 4909, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_322 :
    m9t07p_01aa_evBoxOk 4 ⟨4909, 4925, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_323 :
    m9t07p_01aa_evBoxOk 4 ⟨4925, 4941, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_324 :
    m9t07p_01aa_evBoxOk 4 ⟨4941, 4957, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_325 :
    m9t07p_01aa_evBoxOk 4 ⟨4957, 4973, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_326 :
    m9t07p_01aa_evBoxOk 4 ⟨4973, 4989, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_327 :
    m9t07p_01aa_evBoxOk 4 ⟨4989, 5005, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_328 :
    m9t07p_01aa_evBoxOk 4 ⟨5005, 5021, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_329 :
    m9t07p_01aa_evBoxOk 4 ⟨5021, 5037, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_330 :
    m9t07p_01aa_evBoxOk 4 ⟨5037, 5053, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_331 :
    m9t07p_01aa_evBoxOk 4 ⟨5053, 5069, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_332 :
    m9t07p_01aa_evBoxOk 4 ⟨5069, 5085, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_333 :
    m9t07p_01aa_evBoxOk 4 ⟨5085, 5101, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_334 :
    m9t07p_01aa_evBoxOk 4 ⟨5101, 5117, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_335 :
    m9t07p_01aa_evBoxOk 4 ⟨5117, 5133, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_336 :
    m9t07p_01aa_evBoxOk 4 ⟨5133, 5149, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_337 :
    m9t07p_01aa_evBoxOk 4 ⟨5149, 5165, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_338 :
    m9t07p_01aa_evBoxOk 4 ⟨5165, 5181, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_339 :
    m9t07p_01aa_evBoxOk 4 ⟨5181, 5197, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_340 :
    m9t07p_01aa_evBoxOk 4 ⟨5197, 5213, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_341 :
    m9t07p_01aa_evBoxOk 4 ⟨5213, 5229, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_342 :
    m9t07p_01aa_evBoxOk 4 ⟨5229, 5245, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_343 :
    m9t07p_01aa_evBoxOk 4 ⟨5245, 5261, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_344 :
    m9t07p_01aa_evBoxOk 4 ⟨5261, 5293, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_345 :
    m9t07p_01aa_evBoxOk 4 ⟨5293, 5325, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_346 :
    m9t07p_01aa_evBoxOk 4 ⟨5325, 5357, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_347 :
    m9t07p_01aa_evBoxOk 4 ⟨5357, 5389, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_348 :
    m9t07p_01aa_evBoxOk 4 ⟨5389, 5421, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_349 :
    m9t07p_01aa_evBoxOk 4 ⟨5421, 5453, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_350 :
    m9t07p_01aa_evBoxOk 4 ⟨5453, 5485, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_351 :
    m9t07p_01aa_evBoxOk 4 ⟨5485, 5517, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_352 :
    m9t07p_01aa_evBoxOk 4 ⟨5517, 5549, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_353 :
    m9t07p_01aa_evBoxOk 4 ⟨5549, 5581, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_354 :
    m9t07p_01aa_evBoxOk 4 ⟨5581, 5613, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_355 :
    m9t07p_01aa_evBoxOk 4 ⟨5613, 5645, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_356 :
    m9t07p_01aa_evBoxOk 4 ⟨5645, 5677, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_357 :
    m9t07p_01aa_evBoxOk 4 ⟨5677, 5709, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_358 :
    m9t07p_01aa_evBoxOk 4 ⟨5709, 5741, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_359 :
    m9t07p_01aa_evBoxOk 4 ⟨5741, 5773, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_360 :
    m9t07p_01aa_evBoxOk 4 ⟨5773, 5805, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_361 :
    m9t07p_01aa_evBoxOk 4 ⟨5805, 5837, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_362 :
    m9t07p_01aa_evBoxOk 4 ⟨5837, 5869, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_363 :
    m9t07p_01aa_evBoxOk 4 ⟨5869, 5901, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_364 :
    m9t07p_01aa_evBoxOk 4 ⟨5901, 5933, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_365 :
    m9t07p_01aa_evBoxOk 4 ⟨5933, 5965, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_366 :
    m9t07p_01aa_evBoxOk 4 ⟨5965, 5997, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_367 :
    m9t07p_01aa_evBoxOk 4 ⟨5997, 6029, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_368 :
    m9t07p_01aa_evBoxOk 4 ⟨6029, 6061, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_369 :
    m9t07p_01aa_evBoxOk 4 ⟨6061, 6093, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_370 :
    m9t07p_01aa_evBoxOk 4 ⟨6093, 6125, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_371 :
    m9t07p_01aa_evBoxOk 4 ⟨6125, 6157, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_372 :
    m9t07p_01aa_evBoxOk 4 ⟨6157, 6189, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_373 :
    m9t07p_01aa_evBoxOk 4 ⟨6189, 6221, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_374 :
    m9t07p_01aa_evBoxOk 4 ⟨6221, 6253, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_375 :
    m9t07p_01aa_evBoxOk 4 ⟨6253, 6285, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_376 :
    m9t07p_01aa_evBoxOk 4 ⟨6285, 6349, 512, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_377 :
    m9t07p_01aa_evBoxOk 4 ⟨6349, 6413, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_378 :
    m9t07p_01aa_evBoxOk 4 ⟨6413, 6477, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_379 :
    m9t07p_01aa_evBoxOk 4 ⟨6477, 6541, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_380 :
    m9t07p_01aa_evBoxOk 4 ⟨6541, 6605, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_381 :
    m9t07p_01aa_evBoxOk 4 ⟨6605, 6669, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_382 :
    m9t07p_01aa_evBoxOk 4 ⟨6669, 6733, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_383 :
    m9t07p_01aa_evBoxOk 4 ⟨6733, 6797, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_384 :
    m9t07p_01aa_evBoxOk 4 ⟨6797, 6861, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_385 :
    m9t07p_01aa_evBoxOk 4 ⟨6861, 6925, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_386 :
    m9t07p_01aa_evBoxOk 4 ⟨6925, 6989, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_387 :
    m9t07p_01aa_evBoxOk 4 ⟨6989, 7053, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_388 :
    m9t07p_01aa_evBoxOk 4 ⟨7053, 7117, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_389 :
    m9t07p_01aa_evBoxOk 4 ⟨7117, 7181, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_390 :
    m9t07p_01aa_evBoxOk 4 ⟨7181, 7245, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_391 :
    m9t07p_01aa_evBoxOk 4 ⟨7245, 7309, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_392 :
    m9t07p_01aa_evBoxOk 4 ⟨7309, 7373, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_393 :
    m9t07p_01aa_evBoxOk 4 ⟨7373, 7501, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_394 :
    m9t07p_01aa_evBoxOk 4 ⟨7501, 7629, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_395 :
    m9t07p_01aa_evBoxOk 4 ⟨7629, 7757, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_396 :
    m9t07p_01aa_evBoxOk 4 ⟨7757, 7885, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_397 :
    m9t07p_01aa_evBoxOk 4 ⟨7885, 8013, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_398 :
    m9t07p_01aa_evBoxOk 4 ⟨8013, 8141, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_399 :
    m9t07p_01aa_evBoxOk 4 ⟨8141, 8269, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_400 :
    m9t07p_01aa_evBoxOk 4 ⟨8269, 8397, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_401 :
    m9t07p_01aa_evBoxOk 4 ⟨8397, 8525, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_402 :
    m9t07p_01aa_evBoxOk 4 ⟨8525, 8653, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_403 :
    m9t07p_01aa_evBoxOk 4 ⟨8653, 8781, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_404 :
    m9t07p_01aa_evBoxOk 4 ⟨8781, 8909, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_405 :
    m9t07p_01aa_evBoxOk 4 ⟨8909, 9037, 512, 16, 5, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_406 :
    m9t07p_01aa_evBoxOk 4 ⟨9037, 9165, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_407 :
    m9t07p_01aa_evBoxOk 4 ⟨9165, 9421, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_408 :
    m9t07p_01aa_evBoxOk 4 ⟨9421, 9677, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_409 :
    m9t07p_01aa_evBoxOk 4 ⟨9677, 9933, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_410 :
    m9t07p_01aa_evBoxOk 4 ⟨9933, 10189, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_411 :
    m9t07p_01aa_evBoxOk 4 ⟨10189, 10445, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_412 :
    m9t07p_01aa_evBoxOk 4 ⟨10445, 10701, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_413 :
    m9t07p_01aa_evBoxOk 4 ⟨10701, 10957, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_414 :
    m9t07p_01aa_evBoxOk 4 ⟨10957, 11213, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_415 :
    m9t07p_01aa_evBoxOk 4 ⟨11213, 11469, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_416 :
    m9t07p_01aa_evBoxOk 4 ⟨11469, 11725, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_417 :
    m9t07p_01aa_evBoxOk 4 ⟨11725, 11981, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_418 :
    m9t07p_01aa_evBoxOk 4 ⟨11981, 12493, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_419 :
    m9t07p_01aa_evBoxOk 4 ⟨12493, 13005, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_420 :
    m9t07p_01aa_evBoxOk 4 ⟨13005, 13517, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_421 :
    m9t07p_01aa_evBoxOk 4 ⟨13517, 14029, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_422 :
    m9t07p_01aa_evBoxOk 4 ⟨14029, 14541, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_423 :
    m9t07p_01aa_evBoxOk 4 ⟨14541, 15053, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_424 :
    m9t07p_01aa_evBoxOk 4 ⟨15053, 15565, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_425 :
    m9t07p_01aa_evBoxOk 4 ⟨15565, 16077, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_426 :
    m9t07p_01aa_evBoxOk 4 ⟨16077, 16589, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_427 :
    m9t07p_01aa_evBoxOk 4 ⟨16589, 17101, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_428 :
    m9t07p_01aa_evBoxOk 4 ⟨17101, 17613, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_429 :
    m9t07p_01aa_evBoxOk 4 ⟨17613, 18125, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_430 :
    m9t07p_01aa_evBoxOk 4 ⟨18125, 18637, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_431 :
    m9t07p_01aa_evBoxOk 4 ⟨18637, 19149, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_432 :
    m9t07p_01aa_evBoxOk 4 ⟨19149, 19661, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_433 :
    m9t07p_01aa_evBoxOk 4 ⟨19661, 20685, 512, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_434 :
    m9t07p_01aa_evBoxOk 4 ⟨20685, 21709, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_435 :
    m9t07p_01aa_evBoxOk 4 ⟨21709, 22733, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_436 :
    m9t07p_01aa_evBoxOk 4 ⟨45466, 47309, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_437 :
    m9t07p_01aa_evBoxOk 4 ⟨47309, 49152, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_01aa_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      2757 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      5 1 (m9t07p_01aa_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_59 <|
  hr
private theorem m9t07p_01aa_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      3217 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      2757 512 (m9t07p_01aa_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_119 <|
  hr
private theorem m9t07p_01aa_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      3697 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      3217 512 (m9t07p_01aa_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_179 <|
  hr
private theorem m9t07p_01aa_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      3949 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      3697 512 (m9t07p_01aa_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_239 <|
  hr
private theorem m9t07p_01aa_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      4557 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      3949 512 (m9t07p_01aa_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_299 <|
  hr
private theorem m9t07p_01aa_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      5773 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      4557 512 (m9t07p_01aa_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_359 <|
  hr
private theorem m9t07p_01aa_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      13005 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      5773 512 (m9t07p_01aa_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_419 <|
  hr
private theorem m9t07p_01aa_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      13005 512 m9t07p_01aa_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_01aa_ev4_437 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07p_01aa_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_01aa_m11 m9t07p_01aa_m12 m9t07p_01aa_m22
      m9t07p_01aa_m11Col m9t07p_01aa_m12Col m9t07p_01aa_m22Col
      m9t07p_01aa_hsI m9t07p_01aa_hσI m9t07p_01aa_heI
      4 48 1
      5 1 m9t07p_01aa_ev4_boxes = true :=
  m9t07p_01aa_ev4_ok_s0 <|
  m9t07p_01aa_ev4_ok_s1 <|
  m9t07p_01aa_ev4_ok_s2 <|
  m9t07p_01aa_ev4_ok_s3 <|
  m9t07p_01aa_ev4_ok_s4 <|
  m9t07p_01aa_ev4_ok_s5 <|
  m9t07p_01aa_ev4_ok_s6 <|
  m9t07p_01aa_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
