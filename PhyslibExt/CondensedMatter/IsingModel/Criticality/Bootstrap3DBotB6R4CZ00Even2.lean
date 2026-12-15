/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4CZ00Core

/-!
# Mixed Even Chunk 2 for `[0.51735,0.5177]x[1.399,1.3991]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6r4cz_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4cz_00_ev4_0 :
    b6r4cz_00_evBoxOk 4 ⟨2560, 2561, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_1 :
    b6r4cz_00_evBoxOk 4 ⟨2561, 2563, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_2 :
    b6r4cz_00_evBoxOk 4 ⟨2563, 2565, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_3 :
    b6r4cz_00_evBoxOk 4 ⟨2565, 2567, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_4 :
    b6r4cz_00_evBoxOk 4 ⟨2567, 2569, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_5 :
    b6r4cz_00_evBoxOk 4 ⟨2569, 2571, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_6 :
    b6r4cz_00_evBoxOk 4 ⟨2571, 2573, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_7 :
    b6r4cz_00_evBoxOk 4 ⟨2573, 2575, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_8 :
    b6r4cz_00_evBoxOk 4 ⟨2575, 2577, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_9 :
    b6r4cz_00_evBoxOk 4 ⟨2577, 2579, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_10 :
    b6r4cz_00_evBoxOk 4 ⟨2579, 2581, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_11 :
    b6r4cz_00_evBoxOk 4 ⟨2581, 2583, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_12 :
    b6r4cz_00_evBoxOk 4 ⟨2583, 2585, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_13 :
    b6r4cz_00_evBoxOk 4 ⟨2585, 2587, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_14 :
    b6r4cz_00_evBoxOk 4 ⟨2587, 2589, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_15 :
    b6r4cz_00_evBoxOk 4 ⟨2589, 2591, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_16 :
    b6r4cz_00_evBoxOk 4 ⟨2591, 2593, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_17 :
    b6r4cz_00_evBoxOk 4 ⟨2593, 2595, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_18 :
    b6r4cz_00_evBoxOk 4 ⟨2595, 2597, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_19 :
    b6r4cz_00_evBoxOk 4 ⟨2597, 2601, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_20 :
    b6r4cz_00_evBoxOk 4 ⟨2601, 2605, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_21 :
    b6r4cz_00_evBoxOk 4 ⟨2605, 2609, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_22 :
    b6r4cz_00_evBoxOk 4 ⟨2609, 2613, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_23 :
    b6r4cz_00_evBoxOk 4 ⟨2613, 2617, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_24 :
    b6r4cz_00_evBoxOk 4 ⟨2617, 2621, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_25 :
    b6r4cz_00_evBoxOk 4 ⟨2621, 2625, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_26 :
    b6r4cz_00_evBoxOk 4 ⟨2625, 2629, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_27 :
    b6r4cz_00_evBoxOk 4 ⟨2629, 2633, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_28 :
    b6r4cz_00_evBoxOk 4 ⟨2633, 2641, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_29 :
    b6r4cz_00_evBoxOk 4 ⟨2641, 2649, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_30 :
    b6r4cz_00_evBoxOk 4 ⟨2649, 2657, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_31 :
    b6r4cz_00_evBoxOk 4 ⟨2657, 2665, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_32 :
    b6r4cz_00_evBoxOk 4 ⟨2665, 2673, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_33 :
    b6r4cz_00_evBoxOk 4 ⟨2673, 2681, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_34 :
    b6r4cz_00_evBoxOk 4 ⟨2681, 2689, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_35 :
    b6r4cz_00_evBoxOk 4 ⟨2689, 2697, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_36 :
    b6r4cz_00_evBoxOk 4 ⟨2697, 2705, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_37 :
    b6r4cz_00_evBoxOk 4 ⟨2705, 2713, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_38 :
    b6r4cz_00_evBoxOk 4 ⟨2713, 2721, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_39 :
    b6r4cz_00_evBoxOk 4 ⟨2721, 2729, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_40 :
    b6r4cz_00_evBoxOk 4 ⟨2729, 2733, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_41 :
    b6r4cz_00_evBoxOk 4 ⟨2733, 2737, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_42 :
    b6r4cz_00_evBoxOk 4 ⟨2737, 2741, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_43 :
    b6r4cz_00_evBoxOk 4 ⟨2741, 2745, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_44 :
    b6r4cz_00_evBoxOk 4 ⟨2745, 2749, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_45 :
    b6r4cz_00_evBoxOk 4 ⟨2749, 2753, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_46 :
    b6r4cz_00_evBoxOk 4 ⟨2753, 2757, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_47 :
    b6r4cz_00_evBoxOk 4 ⟨2757, 2761, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_48 :
    b6r4cz_00_evBoxOk 4 ⟨2761, 2765, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_49 :
    b6r4cz_00_evBoxOk 4 ⟨2765, 2769, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_50 :
    b6r4cz_00_evBoxOk 4 ⟨2769, 2773, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_51 :
    b6r4cz_00_evBoxOk 4 ⟨2773, 2775, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_52 :
    b6r4cz_00_evBoxOk 4 ⟨2775, 2777, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_53 :
    b6r4cz_00_evBoxOk 4 ⟨2777, 2779, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_54 :
    b6r4cz_00_evBoxOk 4 ⟨2779, 2781, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_55 :
    b6r4cz_00_evBoxOk 4 ⟨2781, 2783, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_56 :
    b6r4cz_00_evBoxOk 4 ⟨2783, 2785, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_57 :
    b6r4cz_00_evBoxOk 4 ⟨2785, 2787, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_58 :
    b6r4cz_00_evBoxOk 4 ⟨2787, 2789, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_59 :
    b6r4cz_00_evBoxOk 4 ⟨2789, 2791, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_60 :
    b6r4cz_00_evBoxOk 4 ⟨2791, 2793, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_61 :
    b6r4cz_00_evBoxOk 4 ⟨2793, 2795, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_62 :
    b6r4cz_00_evBoxOk 4 ⟨2795, 2797, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_63 :
    b6r4cz_00_evBoxOk 4 ⟨2797, 2799, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_64 :
    b6r4cz_00_evBoxOk 4 ⟨2799, 2801, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_65 :
    b6r4cz_00_evBoxOk 4 ⟨2801, 2803, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_66 :
    b6r4cz_00_evBoxOk 4 ⟨2803, 2805, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_67 :
    b6r4cz_00_evBoxOk 4 ⟨2805, 2807, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_68 :
    b6r4cz_00_evBoxOk 4 ⟨2807, 2809, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_69 :
    b6r4cz_00_evBoxOk 4 ⟨2809, 2811, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_70 :
    b6r4cz_00_evBoxOk 4 ⟨2811, 2813, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_71 :
    b6r4cz_00_evBoxOk 4 ⟨2813, 2815, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_72 :
    b6r4cz_00_evBoxOk 4 ⟨2815, 2817, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_73 :
    b6r4cz_00_evBoxOk 4 ⟨2817, 2821, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_74 :
    b6r4cz_00_evBoxOk 4 ⟨2821, 2825, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_75 :
    b6r4cz_00_evBoxOk 4 ⟨2825, 2829, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_76 :
    b6r4cz_00_evBoxOk 4 ⟨2829, 2833, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_77 :
    b6r4cz_00_evBoxOk 4 ⟨2833, 2837, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_78 :
    b6r4cz_00_evBoxOk 4 ⟨2837, 2841, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_79 :
    b6r4cz_00_evBoxOk 4 ⟨2841, 2845, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_80 :
    b6r4cz_00_evBoxOk 4 ⟨2845, 2849, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_81 :
    b6r4cz_00_evBoxOk 4 ⟨2849, 2853, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_82 :
    b6r4cz_00_evBoxOk 4 ⟨2853, 2857, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_83 :
    b6r4cz_00_evBoxOk 4 ⟨2857, 2861, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_84 :
    b6r4cz_00_evBoxOk 4 ⟨2861, 2865, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_85 :
    b6r4cz_00_evBoxOk 4 ⟨2865, 2869, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_86 :
    b6r4cz_00_evBoxOk 4 ⟨2869, 2877, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_87 :
    b6r4cz_00_evBoxOk 4 ⟨2877, 2885, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_88 :
    b6r4cz_00_evBoxOk 4 ⟨2885, 2893, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_89 :
    b6r4cz_00_evBoxOk 4 ⟨2893, 2901, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_90 :
    b6r4cz_00_evBoxOk 4 ⟨2901, 2909, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_91 :
    b6r4cz_00_evBoxOk 4 ⟨2909, 2917, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_92 :
    b6r4cz_00_evBoxOk 4 ⟨2917, 2925, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_93 :
    b6r4cz_00_evBoxOk 4 ⟨2925, 2933, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_94 :
    b6r4cz_00_evBoxOk 4 ⟨2933, 2941, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_95 :
    b6r4cz_00_evBoxOk 4 ⟨2941, 2949, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_96 :
    b6r4cz_00_evBoxOk 4 ⟨2949, 2957, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_97 :
    b6r4cz_00_evBoxOk 4 ⟨2957, 2965, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_98 :
    b6r4cz_00_evBoxOk 4 ⟨2965, 2973, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_99 :
    b6r4cz_00_evBoxOk 4 ⟨2973, 2981, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_100 :
    b6r4cz_00_evBoxOk 4 ⟨2981, 2989, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_101 :
    b6r4cz_00_evBoxOk 4 ⟨2989, 2997, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_102 :
    b6r4cz_00_evBoxOk 4 ⟨2997, 3005, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_103 :
    b6r4cz_00_evBoxOk 4 ⟨3005, 3013, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_104 :
    b6r4cz_00_evBoxOk 4 ⟨3013, 3021, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_105 :
    b6r4cz_00_evBoxOk 4 ⟨3021, 3029, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_106 :
    b6r4cz_00_evBoxOk 4 ⟨3029, 3037, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_107 :
    b6r4cz_00_evBoxOk 4 ⟨3037, 3045, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_108 :
    b6r4cz_00_evBoxOk 4 ⟨3045, 3053, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_109 :
    b6r4cz_00_evBoxOk 4 ⟨3053, 3069, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_110 :
    b6r4cz_00_evBoxOk 4 ⟨3069, 3085, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_111 :
    b6r4cz_00_evBoxOk 4 ⟨3085, 3101, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_112 :
    b6r4cz_00_evBoxOk 4 ⟨3101, 3117, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_113 :
    b6r4cz_00_evBoxOk 4 ⟨3117, 3133, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_114 :
    b6r4cz_00_evBoxOk 4 ⟨3133, 3149, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_115 :
    b6r4cz_00_evBoxOk 4 ⟨3149, 3165, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_116 :
    b6r4cz_00_evBoxOk 4 ⟨3165, 3181, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_117 :
    b6r4cz_00_evBoxOk 4 ⟨3181, 3197, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_118 :
    b6r4cz_00_evBoxOk 4 ⟨3197, 3213, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_119 :
    b6r4cz_00_evBoxOk 4 ⟨3213, 3229, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_120 :
    b6r4cz_00_evBoxOk 4 ⟨3229, 3245, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_121 :
    b6r4cz_00_evBoxOk 4 ⟨3245, 3261, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_122 :
    b6r4cz_00_evBoxOk 4 ⟨3261, 3277, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_123 :
    b6r4cz_00_evBoxOk 4 ⟨3277, 3293, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_124 :
    b6r4cz_00_evBoxOk 4 ⟨3293, 3309, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_125 :
    b6r4cz_00_evBoxOk 4 ⟨3309, 3325, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_126 :
    b6r4cz_00_evBoxOk 4 ⟨3325, 3341, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_127 :
    b6r4cz_00_evBoxOk 4 ⟨3341, 3357, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_128 :
    b6r4cz_00_evBoxOk 4 ⟨3357, 3373, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_129 :
    b6r4cz_00_evBoxOk 4 ⟨3373, 3389, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_130 :
    b6r4cz_00_evBoxOk 4 ⟨3389, 3405, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_131 :
    b6r4cz_00_evBoxOk 4 ⟨3405, 3421, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_132 :
    b6r4cz_00_evBoxOk 4 ⟨3421, 3437, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_133 :
    b6r4cz_00_evBoxOk 4 ⟨3437, 3453, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_134 :
    b6r4cz_00_evBoxOk 4 ⟨3453, 3469, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_135 :
    b6r4cz_00_evBoxOk 4 ⟨3469, 3485, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_136 :
    b6r4cz_00_evBoxOk 4 ⟨3485, 3501, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_137 :
    b6r4cz_00_evBoxOk 4 ⟨3501, 3517, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_138 :
    b6r4cz_00_evBoxOk 4 ⟨3517, 3533, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_139 :
    b6r4cz_00_evBoxOk 4 ⟨3533, 3541, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_140 :
    b6r4cz_00_evBoxOk 4 ⟨3541, 3549, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_141 :
    b6r4cz_00_evBoxOk 4 ⟨3549, 3557, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_142 :
    b6r4cz_00_evBoxOk 4 ⟨3557, 3565, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_143 :
    b6r4cz_00_evBoxOk 4 ⟨3565, 3573, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_144 :
    b6r4cz_00_evBoxOk 4 ⟨3573, 3581, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_145 :
    b6r4cz_00_evBoxOk 4 ⟨3581, 3589, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_146 :
    b6r4cz_00_evBoxOk 4 ⟨3589, 3597, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_147 :
    b6r4cz_00_evBoxOk 4 ⟨3597, 3605, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_148 :
    b6r4cz_00_evBoxOk 4 ⟨3605, 3613, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_149 :
    b6r4cz_00_evBoxOk 4 ⟨3613, 3621, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_150 :
    b6r4cz_00_evBoxOk 4 ⟨3621, 3629, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_151 :
    b6r4cz_00_evBoxOk 4 ⟨3629, 3637, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_152 :
    b6r4cz_00_evBoxOk 4 ⟨3637, 3645, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_153 :
    b6r4cz_00_evBoxOk 4 ⟨3645, 3653, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_154 :
    b6r4cz_00_evBoxOk 4 ⟨3653, 3661, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_155 :
    b6r4cz_00_evBoxOk 4 ⟨3661, 3669, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_156 :
    b6r4cz_00_evBoxOk 4 ⟨3669, 3677, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_157 :
    b6r4cz_00_evBoxOk 4 ⟨3677, 3681, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_158 :
    b6r4cz_00_evBoxOk 4 ⟨3681, 3685, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_159 :
    b6r4cz_00_evBoxOk 4 ⟨3685, 3689, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_160 :
    b6r4cz_00_evBoxOk 4 ⟨3689, 3693, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_161 :
    b6r4cz_00_evBoxOk 4 ⟨3693, 3697, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_162 :
    b6r4cz_00_evBoxOk 4 ⟨3697, 3701, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_163 :
    b6r4cz_00_evBoxOk 4 ⟨3701, 3705, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_164 :
    b6r4cz_00_evBoxOk 4 ⟨3705, 3709, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_165 :
    b6r4cz_00_evBoxOk 4 ⟨3709, 3713, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_166 :
    b6r4cz_00_evBoxOk 4 ⟨3713, 3717, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_167 :
    b6r4cz_00_evBoxOk 4 ⟨3717, 3721, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_168 :
    b6r4cz_00_evBoxOk 4 ⟨3721, 3725, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_169 :
    b6r4cz_00_evBoxOk 4 ⟨3725, 3729, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_170 :
    b6r4cz_00_evBoxOk 4 ⟨3729, 3731, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_171 :
    b6r4cz_00_evBoxOk 4 ⟨3731, 3733, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_172 :
    b6r4cz_00_evBoxOk 4 ⟨3733, 3735, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_173 :
    b6r4cz_00_evBoxOk 4 ⟨3735, 3737, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_174 :
    b6r4cz_00_evBoxOk 4 ⟨3737, 3739, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_175 :
    b6r4cz_00_evBoxOk 4 ⟨3739, 3741, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_176 :
    b6r4cz_00_evBoxOk 4 ⟨3741, 3743, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_177 :
    b6r4cz_00_evBoxOk 4 ⟨3743, 3745, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_178 :
    b6r4cz_00_evBoxOk 4 ⟨3745, 3747, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_179 :
    b6r4cz_00_evBoxOk 4 ⟨3747, 3749, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_180 :
    b6r4cz_00_evBoxOk 4 ⟨3749, 3751, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_181 :
    b6r4cz_00_evBoxOk 4 ⟨3751, 3753, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_182 :
    b6r4cz_00_evBoxOk 4 ⟨3753, 3755, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_183 :
    b6r4cz_00_evBoxOk 4 ⟨3755, 3757, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_184 :
    b6r4cz_00_evBoxOk 4 ⟨3757, 3759, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_185 :
    b6r4cz_00_evBoxOk 4 ⟨3759, 3761, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_186 :
    b6r4cz_00_evBoxOk 4 ⟨3761, 3763, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_187 :
    b6r4cz_00_evBoxOk 4 ⟨3763, 3765, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_188 :
    b6r4cz_00_evBoxOk 4 ⟨3765, 3767, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_189 :
    b6r4cz_00_evBoxOk 4 ⟨3767, 3769, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_190 :
    b6r4cz_00_evBoxOk 4 ⟨3769, 3771, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_191 :
    b6r4cz_00_evBoxOk 4 ⟨3771, 3773, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_192 :
    b6r4cz_00_evBoxOk 4 ⟨3773, 3775, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_193 :
    b6r4cz_00_evBoxOk 4 ⟨3775, 3777, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_194 :
    b6r4cz_00_evBoxOk 4 ⟨3777, 3779, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_195 :
    b6r4cz_00_evBoxOk 4 ⟨3779, 3781, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_196 :
    b6r4cz_00_evBoxOk 4 ⟨3781, 3783, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_197 :
    b6r4cz_00_evBoxOk 4 ⟨3783, 3785, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_198 :
    b6r4cz_00_evBoxOk 4 ⟨3785, 3787, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_199 :
    b6r4cz_00_evBoxOk 4 ⟨3787, 3789, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_200 :
    b6r4cz_00_evBoxOk 4 ⟨3789, 3791, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_201 :
    b6r4cz_00_evBoxOk 4 ⟨3791, 3793, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_202 :
    b6r4cz_00_evBoxOk 4 ⟨3793, 3795, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_203 :
    b6r4cz_00_evBoxOk 4 ⟨3795, 3799, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_204 :
    b6r4cz_00_evBoxOk 4 ⟨3799, 3803, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_205 :
    b6r4cz_00_evBoxOk 4 ⟨3803, 3807, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_206 :
    b6r4cz_00_evBoxOk 4 ⟨3807, 3811, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_207 :
    b6r4cz_00_evBoxOk 4 ⟨3811, 3815, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_208 :
    b6r4cz_00_evBoxOk 4 ⟨3815, 3819, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_209 :
    b6r4cz_00_evBoxOk 4 ⟨3819, 3823, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_210 :
    b6r4cz_00_evBoxOk 4 ⟨3823, 3827, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_211 :
    b6r4cz_00_evBoxOk 4 ⟨3827, 3831, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_212 :
    b6r4cz_00_evBoxOk 4 ⟨3831, 3835, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_213 :
    b6r4cz_00_evBoxOk 4 ⟨3835, 3839, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_214 :
    b6r4cz_00_evBoxOk 4 ⟨3839, 3843, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_215 :
    b6r4cz_00_evBoxOk 4 ⟨3843, 3847, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_216 :
    b6r4cz_00_evBoxOk 4 ⟨3847, 3851, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_217 :
    b6r4cz_00_evBoxOk 4 ⟨3851, 3855, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_218 :
    b6r4cz_00_evBoxOk 4 ⟨3855, 3859, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_219 :
    b6r4cz_00_evBoxOk 4 ⟨3859, 3863, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_220 :
    b6r4cz_00_evBoxOk 4 ⟨3863, 3867, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_221 :
    b6r4cz_00_evBoxOk 4 ⟨3867, 3871, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_222 :
    b6r4cz_00_evBoxOk 4 ⟨3871, 3875, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_223 :
    b6r4cz_00_evBoxOk 4 ⟨3875, 3879, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_224 :
    b6r4cz_00_evBoxOk 4 ⟨3879, 3883, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_225 :
    b6r4cz_00_evBoxOk 4 ⟨3883, 3887, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_226 :
    b6r4cz_00_evBoxOk 4 ⟨3887, 3891, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_227 :
    b6r4cz_00_evBoxOk 4 ⟨3891, 3895, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_228 :
    b6r4cz_00_evBoxOk 4 ⟨3895, 3899, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_229 :
    b6r4cz_00_evBoxOk 4 ⟨3899, 3903, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_230 :
    b6r4cz_00_evBoxOk 4 ⟨3903, 3907, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_231 :
    b6r4cz_00_evBoxOk 4 ⟨3907, 3911, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_232 :
    b6r4cz_00_evBoxOk 4 ⟨3911, 3915, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_233 :
    b6r4cz_00_evBoxOk 4 ⟨3915, 3919, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_234 :
    b6r4cz_00_evBoxOk 4 ⟨3919, 3923, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_235 :
    b6r4cz_00_evBoxOk 4 ⟨3923, 3927, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_236 :
    b6r4cz_00_evBoxOk 4 ⟨3927, 3931, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_237 :
    b6r4cz_00_evBoxOk 4 ⟨3931, 3935, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_238 :
    b6r4cz_00_evBoxOk 4 ⟨3935, 3939, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_239 :
    b6r4cz_00_evBoxOk 4 ⟨3939, 3943, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_240 :
    b6r4cz_00_evBoxOk 4 ⟨3943, 3947, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_241 :
    b6r4cz_00_evBoxOk 4 ⟨3947, 3951, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_242 :
    b6r4cz_00_evBoxOk 4 ⟨3951, 3955, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_243 :
    b6r4cz_00_evBoxOk 4 ⟨3955, 3959, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_244 :
    b6r4cz_00_evBoxOk 4 ⟨3959, 3963, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_245 :
    b6r4cz_00_evBoxOk 4 ⟨3963, 3967, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_246 :
    b6r4cz_00_evBoxOk 4 ⟨3967, 3971, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_247 :
    b6r4cz_00_evBoxOk 4 ⟨3971, 3975, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_248 :
    b6r4cz_00_evBoxOk 4 ⟨3975, 3979, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_249 :
    b6r4cz_00_evBoxOk 4 ⟨3979, 3983, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_250 :
    b6r4cz_00_evBoxOk 4 ⟨3983, 3987, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_251 :
    b6r4cz_00_evBoxOk 4 ⟨3987, 3991, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_252 :
    b6r4cz_00_evBoxOk 4 ⟨3991, 3995, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_253 :
    b6r4cz_00_evBoxOk 4 ⟨3995, 3999, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_254 :
    b6r4cz_00_evBoxOk 4 ⟨3999, 4003, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_255 :
    b6r4cz_00_evBoxOk 4 ⟨4003, 4007, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_256 :
    b6r4cz_00_evBoxOk 4 ⟨4007, 4011, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_257 :
    b6r4cz_00_evBoxOk 4 ⟨4011, 4015, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_258 :
    b6r4cz_00_evBoxOk 4 ⟨4015, 4019, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_259 :
    b6r4cz_00_evBoxOk 4 ⟨4019, 4023, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_260 :
    b6r4cz_00_evBoxOk 4 ⟨4023, 4027, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_261 :
    b6r4cz_00_evBoxOk 4 ⟨4027, 4031, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_262 :
    b6r4cz_00_evBoxOk 4 ⟨4031, 4035, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_263 :
    b6r4cz_00_evBoxOk 4 ⟨4035, 4039, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_264 :
    b6r4cz_00_evBoxOk 4 ⟨4039, 4043, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_265 :
    b6r4cz_00_evBoxOk 4 ⟨4043, 4047, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_266 :
    b6r4cz_00_evBoxOk 4 ⟨4047, 4051, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_267 :
    b6r4cz_00_evBoxOk 4 ⟨4051, 4055, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_268 :
    b6r4cz_00_evBoxOk 4 ⟨4055, 4059, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_269 :
    b6r4cz_00_evBoxOk 4 ⟨4059, 4063, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_270 :
    b6r4cz_00_evBoxOk 4 ⟨4063, 4067, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_271 :
    b6r4cz_00_evBoxOk 4 ⟨4067, 4071, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_272 :
    b6r4cz_00_evBoxOk 4 ⟨4071, 4075, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_273 :
    b6r4cz_00_evBoxOk 4 ⟨4075, 4079, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_274 :
    b6r4cz_00_evBoxOk 4 ⟨4079, 4083, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_275 :
    b6r4cz_00_evBoxOk 4 ⟨4083, 4087, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_276 :
    b6r4cz_00_evBoxOk 4 ⟨4087, 4091, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_277 :
    b6r4cz_00_evBoxOk 4 ⟨4091, 4095, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_278 :
    b6r4cz_00_evBoxOk 4 ⟨4095, 4099, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_279 :
    b6r4cz_00_evBoxOk 4 ⟨4099, 4103, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_280 :
    b6r4cz_00_evBoxOk 4 ⟨4103, 4107, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_281 :
    b6r4cz_00_evBoxOk 4 ⟨4107, 4111, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_282 :
    b6r4cz_00_evBoxOk 4 ⟨4111, 4115, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_283 :
    b6r4cz_00_evBoxOk 4 ⟨4115, 4119, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_284 :
    b6r4cz_00_evBoxOk 4 ⟨4119, 4123, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_285 :
    b6r4cz_00_evBoxOk 4 ⟨4123, 4127, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_286 :
    b6r4cz_00_evBoxOk 4 ⟨4127, 4131, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_287 :
    b6r4cz_00_evBoxOk 4 ⟨4131, 4135, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_288 :
    b6r4cz_00_evBoxOk 4 ⟨4135, 4139, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_289 :
    b6r4cz_00_evBoxOk 4 ⟨4139, 4143, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_290 :
    b6r4cz_00_evBoxOk 4 ⟨4143, 4147, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_291 :
    b6r4cz_00_evBoxOk 4 ⟨4147, 4151, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_292 :
    b6r4cz_00_evBoxOk 4 ⟨4151, 4155, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_293 :
    b6r4cz_00_evBoxOk 4 ⟨4155, 4159, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_294 :
    b6r4cz_00_evBoxOk 4 ⟨4159, 4163, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_295 :
    b6r4cz_00_evBoxOk 4 ⟨4163, 4167, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_296 :
    b6r4cz_00_evBoxOk 4 ⟨4167, 4171, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_297 :
    b6r4cz_00_evBoxOk 4 ⟨4171, 4175, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_298 :
    b6r4cz_00_evBoxOk 4 ⟨4175, 4179, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_299 :
    b6r4cz_00_evBoxOk 4 ⟨4179, 4183, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_300 :
    b6r4cz_00_evBoxOk 4 ⟨4183, 4187, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_301 :
    b6r4cz_00_evBoxOk 4 ⟨4187, 4191, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_302 :
    b6r4cz_00_evBoxOk 4 ⟨4191, 4195, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_303 :
    b6r4cz_00_evBoxOk 4 ⟨4195, 4199, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_304 :
    b6r4cz_00_evBoxOk 4 ⟨4199, 4203, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_305 :
    b6r4cz_00_evBoxOk 4 ⟨4203, 4207, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_306 :
    b6r4cz_00_evBoxOk 4 ⟨4207, 4211, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_307 :
    b6r4cz_00_evBoxOk 4 ⟨4211, 4215, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_308 :
    b6r4cz_00_evBoxOk 4 ⟨4215, 4219, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_309 :
    b6r4cz_00_evBoxOk 4 ⟨4219, 4223, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_310 :
    b6r4cz_00_evBoxOk 4 ⟨4223, 4227, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_311 :
    b6r4cz_00_evBoxOk 4 ⟨4227, 4231, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_312 :
    b6r4cz_00_evBoxOk 4 ⟨4231, 4235, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_313 :
    b6r4cz_00_evBoxOk 4 ⟨4235, 4239, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_314 :
    b6r4cz_00_evBoxOk 4 ⟨4239, 4243, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_315 :
    b6r4cz_00_evBoxOk 4 ⟨4243, 4247, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_316 :
    b6r4cz_00_evBoxOk 4 ⟨4247, 4251, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_317 :
    b6r4cz_00_evBoxOk 4 ⟨4251, 4255, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_318 :
    b6r4cz_00_evBoxOk 4 ⟨4255, 4259, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_319 :
    b6r4cz_00_evBoxOk 4 ⟨4259, 4263, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_320 :
    b6r4cz_00_evBoxOk 4 ⟨4263, 4267, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_321 :
    b6r4cz_00_evBoxOk 4 ⟨4267, 4271, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_322 :
    b6r4cz_00_evBoxOk 4 ⟨4271, 4275, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_323 :
    b6r4cz_00_evBoxOk 4 ⟨4275, 4279, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_324 :
    b6r4cz_00_evBoxOk 4 ⟨4279, 4283, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_325 :
    b6r4cz_00_evBoxOk 4 ⟨4283, 4287, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_326 :
    b6r4cz_00_evBoxOk 4 ⟨4287, 4291, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_327 :
    b6r4cz_00_evBoxOk 4 ⟨4291, 4295, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_328 :
    b6r4cz_00_evBoxOk 4 ⟨4295, 4299, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_329 :
    b6r4cz_00_evBoxOk 4 ⟨4299, 4303, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_330 :
    b6r4cz_00_evBoxOk 4 ⟨4303, 4307, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_331 :
    b6r4cz_00_evBoxOk 4 ⟨4307, 4311, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_332 :
    b6r4cz_00_evBoxOk 4 ⟨4311, 4315, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_333 :
    b6r4cz_00_evBoxOk 4 ⟨4315, 4319, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_334 :
    b6r4cz_00_evBoxOk 4 ⟨4319, 4323, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_335 :
    b6r4cz_00_evBoxOk 4 ⟨4323, 4327, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_336 :
    b6r4cz_00_evBoxOk 4 ⟨4327, 4331, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_337 :
    b6r4cz_00_evBoxOk 4 ⟨4331, 4339, 512, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_338 :
    b6r4cz_00_evBoxOk 4 ⟨4339, 4347, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_339 :
    b6r4cz_00_evBoxOk 4 ⟨4347, 4355, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_340 :
    b6r4cz_00_evBoxOk 4 ⟨4355, 4363, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_341 :
    b6r4cz_00_evBoxOk 4 ⟨4363, 4371, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_342 :
    b6r4cz_00_evBoxOk 4 ⟨4371, 4379, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_343 :
    b6r4cz_00_evBoxOk 4 ⟨4379, 4387, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_344 :
    b6r4cz_00_evBoxOk 4 ⟨4387, 4395, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_345 :
    b6r4cz_00_evBoxOk 4 ⟨4395, 4403, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_346 :
    b6r4cz_00_evBoxOk 4 ⟨4403, 4411, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_347 :
    b6r4cz_00_evBoxOk 4 ⟨4411, 4419, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_348 :
    b6r4cz_00_evBoxOk 4 ⟨4419, 4427, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_349 :
    b6r4cz_00_evBoxOk 4 ⟨4427, 4435, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_350 :
    b6r4cz_00_evBoxOk 4 ⟨4435, 4443, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_351 :
    b6r4cz_00_evBoxOk 4 ⟨4443, 4451, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_352 :
    b6r4cz_00_evBoxOk 4 ⟨4451, 4459, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_353 :
    b6r4cz_00_evBoxOk 4 ⟨4459, 4467, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_354 :
    b6r4cz_00_evBoxOk 4 ⟨4467, 4475, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_355 :
    b6r4cz_00_evBoxOk 4 ⟨4475, 4483, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_356 :
    b6r4cz_00_evBoxOk 4 ⟨4483, 4491, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_357 :
    b6r4cz_00_evBoxOk 4 ⟨4491, 4499, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_358 :
    b6r4cz_00_evBoxOk 4 ⟨4499, 4507, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_359 :
    b6r4cz_00_evBoxOk 4 ⟨4507, 4515, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_360 :
    b6r4cz_00_evBoxOk 4 ⟨4515, 4523, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_361 :
    b6r4cz_00_evBoxOk 4 ⟨4523, 4531, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_362 :
    b6r4cz_00_evBoxOk 4 ⟨4531, 4539, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_363 :
    b6r4cz_00_evBoxOk 4 ⟨4539, 4547, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_364 :
    b6r4cz_00_evBoxOk 4 ⟨4547, 4555, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_365 :
    b6r4cz_00_evBoxOk 4 ⟨4555, 4563, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_366 :
    b6r4cz_00_evBoxOk 4 ⟨4563, 4571, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_367 :
    b6r4cz_00_evBoxOk 4 ⟨4571, 4579, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_368 :
    b6r4cz_00_evBoxOk 4 ⟨4579, 4587, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_369 :
    b6r4cz_00_evBoxOk 4 ⟨4587, 4595, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_370 :
    b6r4cz_00_evBoxOk 4 ⟨4595, 4603, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_371 :
    b6r4cz_00_evBoxOk 4 ⟨4603, 4611, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_372 :
    b6r4cz_00_evBoxOk 4 ⟨4611, 4619, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_373 :
    b6r4cz_00_evBoxOk 4 ⟨4619, 4627, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_374 :
    b6r4cz_00_evBoxOk 4 ⟨4627, 4635, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_375 :
    b6r4cz_00_evBoxOk 4 ⟨4635, 4643, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_376 :
    b6r4cz_00_evBoxOk 4 ⟨4643, 4651, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_377 :
    b6r4cz_00_evBoxOk 4 ⟨4651, 4659, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_378 :
    b6r4cz_00_evBoxOk 4 ⟨4659, 4667, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_379 :
    b6r4cz_00_evBoxOk 4 ⟨4667, 4675, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_380 :
    b6r4cz_00_evBoxOk 4 ⟨4675, 4683, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_381 :
    b6r4cz_00_evBoxOk 4 ⟨4683, 4691, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_382 :
    b6r4cz_00_evBoxOk 4 ⟨4691, 4699, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_383 :
    b6r4cz_00_evBoxOk 4 ⟨4699, 4707, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_384 :
    b6r4cz_00_evBoxOk 4 ⟨4707, 4715, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_385 :
    b6r4cz_00_evBoxOk 4 ⟨4715, 4723, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_386 :
    b6r4cz_00_evBoxOk 4 ⟨4723, 4731, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_387 :
    b6r4cz_00_evBoxOk 4 ⟨4731, 4739, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_388 :
    b6r4cz_00_evBoxOk 4 ⟨4739, 4747, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_389 :
    b6r4cz_00_evBoxOk 4 ⟨4747, 4755, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_390 :
    b6r4cz_00_evBoxOk 4 ⟨4755, 4763, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_391 :
    b6r4cz_00_evBoxOk 4 ⟨4763, 4771, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_392 :
    b6r4cz_00_evBoxOk 4 ⟨4771, 4779, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_393 :
    b6r4cz_00_evBoxOk 4 ⟨4779, 4787, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_394 :
    b6r4cz_00_evBoxOk 4 ⟨4787, 4795, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_395 :
    b6r4cz_00_evBoxOk 4 ⟨4795, 4803, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_396 :
    b6r4cz_00_evBoxOk 4 ⟨4803, 4811, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_397 :
    b6r4cz_00_evBoxOk 4 ⟨4811, 4819, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_398 :
    b6r4cz_00_evBoxOk 4 ⟨4819, 4827, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_399 :
    b6r4cz_00_evBoxOk 4 ⟨4827, 4835, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_400 :
    b6r4cz_00_evBoxOk 4 ⟨4835, 4843, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_401 :
    b6r4cz_00_evBoxOk 4 ⟨4843, 4851, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_402 :
    b6r4cz_00_evBoxOk 4 ⟨4851, 4859, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_403 :
    b6r4cz_00_evBoxOk 4 ⟨4859, 4867, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_404 :
    b6r4cz_00_evBoxOk 4 ⟨4867, 4875, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_405 :
    b6r4cz_00_evBoxOk 4 ⟨4875, 4883, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_406 :
    b6r4cz_00_evBoxOk 4 ⟨4883, 4891, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_407 :
    b6r4cz_00_evBoxOk 4 ⟨4891, 4899, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_408 :
    b6r4cz_00_evBoxOk 4 ⟨4899, 4907, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_409 :
    b6r4cz_00_evBoxOk 4 ⟨4907, 4915, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_410 :
    b6r4cz_00_evBoxOk 4 ⟨4915, 4923, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_411 :
    b6r4cz_00_evBoxOk 4 ⟨4923, 4931, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_412 :
    b6r4cz_00_evBoxOk 4 ⟨4931, 4939, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_413 :
    b6r4cz_00_evBoxOk 4 ⟨4939, 4947, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_414 :
    b6r4cz_00_evBoxOk 4 ⟨4947, 4955, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_415 :
    b6r4cz_00_evBoxOk 4 ⟨4955, 4963, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_416 :
    b6r4cz_00_evBoxOk 4 ⟨4963, 4971, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_417 :
    b6r4cz_00_evBoxOk 4 ⟨4971, 4979, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_418 :
    b6r4cz_00_evBoxOk 4 ⟨4979, 4987, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_419 :
    b6r4cz_00_evBoxOk 4 ⟨4987, 4995, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_420 :
    b6r4cz_00_evBoxOk 4 ⟨4995, 5003, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_421 :
    b6r4cz_00_evBoxOk 4 ⟨5003, 5011, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_422 :
    b6r4cz_00_evBoxOk 4 ⟨5011, 5019, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_423 :
    b6r4cz_00_evBoxOk 4 ⟨5019, 5027, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_424 :
    b6r4cz_00_evBoxOk 4 ⟨5027, 5035, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_425 :
    b6r4cz_00_evBoxOk 4 ⟨5035, 5043, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_426 :
    b6r4cz_00_evBoxOk 4 ⟨5043, 5051, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_427 :
    b6r4cz_00_evBoxOk 4 ⟨5051, 5059, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_428 :
    b6r4cz_00_evBoxOk 4 ⟨5059, 5067, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_429 :
    b6r4cz_00_evBoxOk 4 ⟨5067, 5075, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_430 :
    b6r4cz_00_evBoxOk 4 ⟨5075, 5083, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_431 :
    b6r4cz_00_evBoxOk 4 ⟨5083, 5091, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_432 :
    b6r4cz_00_evBoxOk 4 ⟨5091, 5099, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_433 :
    b6r4cz_00_evBoxOk 4 ⟨5099, 5107, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_434 :
    b6r4cz_00_evBoxOk 4 ⟨5107, 5115, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_435 :
    b6r4cz_00_evBoxOk 4 ⟨5115, 5123, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_436 :
    b6r4cz_00_evBoxOk 4 ⟨5123, 5131, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_437 :
    b6r4cz_00_evBoxOk 4 ⟨5131, 5139, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_438 :
    b6r4cz_00_evBoxOk 4 ⟨5139, 5147, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_439 :
    b6r4cz_00_evBoxOk 4 ⟨5147, 5151, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_440 :
    b6r4cz_00_evBoxOk 4 ⟨5151, 5155, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_441 :
    b6r4cz_00_evBoxOk 4 ⟨5155, 5159, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_442 :
    b6r4cz_00_evBoxOk 4 ⟨5159, 5163, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_443 :
    b6r4cz_00_evBoxOk 4 ⟨5163, 5167, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_444 :
    b6r4cz_00_evBoxOk 4 ⟨5167, 5171, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_445 :
    b6r4cz_00_evBoxOk 4 ⟨5171, 5175, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_446 :
    b6r4cz_00_evBoxOk 4 ⟨5175, 5179, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_447 :
    b6r4cz_00_evBoxOk 4 ⟨5179, 5183, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_448 :
    b6r4cz_00_evBoxOk 4 ⟨5183, 5187, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_449 :
    b6r4cz_00_evBoxOk 4 ⟨5187, 5191, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_450 :
    b6r4cz_00_evBoxOk 4 ⟨5191, 5195, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_451 :
    b6r4cz_00_evBoxOk 4 ⟨5195, 5199, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_452 :
    b6r4cz_00_evBoxOk 4 ⟨5199, 5203, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_453 :
    b6r4cz_00_evBoxOk 4 ⟨5203, 5207, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_454 :
    b6r4cz_00_evBoxOk 4 ⟨5207, 5211, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_455 :
    b6r4cz_00_evBoxOk 4 ⟨5211, 5215, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_456 :
    b6r4cz_00_evBoxOk 4 ⟨5215, 5219, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_457 :
    b6r4cz_00_evBoxOk 4 ⟨5219, 5223, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_458 :
    b6r4cz_00_evBoxOk 4 ⟨5223, 5227, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_459 :
    b6r4cz_00_evBoxOk 4 ⟨5227, 5231, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_460 :
    b6r4cz_00_evBoxOk 4 ⟨5231, 5235, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_461 :
    b6r4cz_00_evBoxOk 4 ⟨5235, 5239, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_462 :
    b6r4cz_00_evBoxOk 4 ⟨5239, 5243, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_463 :
    b6r4cz_00_evBoxOk 4 ⟨5243, 5247, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_464 :
    b6r4cz_00_evBoxOk 4 ⟨5247, 5251, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_465 :
    b6r4cz_00_evBoxOk 4 ⟨5251, 5255, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_466 :
    b6r4cz_00_evBoxOk 4 ⟨5255, 5259, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_467 :
    b6r4cz_00_evBoxOk 4 ⟨5259, 5263, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_468 :
    b6r4cz_00_evBoxOk 4 ⟨5263, 5267, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_469 :
    b6r4cz_00_evBoxOk 4 ⟨5267, 5271, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_470 :
    b6r4cz_00_evBoxOk 4 ⟨5271, 5275, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_471 :
    b6r4cz_00_evBoxOk 4 ⟨5275, 5279, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_472 :
    b6r4cz_00_evBoxOk 4 ⟨5279, 5283, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_473 :
    b6r4cz_00_evBoxOk 4 ⟨5283, 5287, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_474 :
    b6r4cz_00_evBoxOk 4 ⟨5287, 5291, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_475 :
    b6r4cz_00_evBoxOk 4 ⟨5291, 5295, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_476 :
    b6r4cz_00_evBoxOk 4 ⟨5295, 5299, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_477 :
    b6r4cz_00_evBoxOk 4 ⟨5299, 5303, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_478 :
    b6r4cz_00_evBoxOk 4 ⟨5303, 5307, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_479 :
    b6r4cz_00_evBoxOk 4 ⟨5307, 5311, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_480 :
    b6r4cz_00_evBoxOk 4 ⟨5311, 5315, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_481 :
    b6r4cz_00_evBoxOk 4 ⟨5315, 5319, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_482 :
    b6r4cz_00_evBoxOk 4 ⟨5319, 5323, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_483 :
    b6r4cz_00_evBoxOk 4 ⟨5323, 5327, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_484 :
    b6r4cz_00_evBoxOk 4 ⟨5327, 5331, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_485 :
    b6r4cz_00_evBoxOk 4 ⟨5331, 5335, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_486 :
    b6r4cz_00_evBoxOk 4 ⟨5335, 5343, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_487 :
    b6r4cz_00_evBoxOk 4 ⟨5343, 5351, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_488 :
    b6r4cz_00_evBoxOk 4 ⟨5351, 5359, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_489 :
    b6r4cz_00_evBoxOk 4 ⟨5359, 5367, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_490 :
    b6r4cz_00_evBoxOk 4 ⟨5367, 5375, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_491 :
    b6r4cz_00_evBoxOk 4 ⟨5375, 5383, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_492 :
    b6r4cz_00_evBoxOk 4 ⟨5383, 5391, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_493 :
    b6r4cz_00_evBoxOk 4 ⟨5391, 5399, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_494 :
    b6r4cz_00_evBoxOk 4 ⟨5399, 5407, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_495 :
    b6r4cz_00_evBoxOk 4 ⟨5407, 5415, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_496 :
    b6r4cz_00_evBoxOk 4 ⟨5415, 5423, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_497 :
    b6r4cz_00_evBoxOk 4 ⟨5423, 5431, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_498 :
    b6r4cz_00_evBoxOk 4 ⟨5431, 5439, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_499 :
    b6r4cz_00_evBoxOk 4 ⟨5439, 5447, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_500 :
    b6r4cz_00_evBoxOk 4 ⟨5447, 5455, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_501 :
    b6r4cz_00_evBoxOk 4 ⟨5455, 5463, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_502 :
    b6r4cz_00_evBoxOk 4 ⟨5463, 5471, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_503 :
    b6r4cz_00_evBoxOk 4 ⟨5471, 5479, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_504 :
    b6r4cz_00_evBoxOk 4 ⟨5479, 5487, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_505 :
    b6r4cz_00_evBoxOk 4 ⟨5487, 5495, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_506 :
    b6r4cz_00_evBoxOk 4 ⟨5495, 5511, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_507 :
    b6r4cz_00_evBoxOk 4 ⟨5511, 5527, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_508 :
    b6r4cz_00_evBoxOk 4 ⟨5527, 5543, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_509 :
    b6r4cz_00_evBoxOk 4 ⟨5543, 5559, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_510 :
    b6r4cz_00_evBoxOk 4 ⟨5559, 5575, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_511 :
    b6r4cz_00_evBoxOk 4 ⟨5575, 5591, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_512 :
    b6r4cz_00_evBoxOk 4 ⟨5591, 5607, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_513 :
    b6r4cz_00_evBoxOk 4 ⟨5607, 5623, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_514 :
    b6r4cz_00_evBoxOk 4 ⟨5623, 5639, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_515 :
    b6r4cz_00_evBoxOk 4 ⟨5639, 5655, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_516 :
    b6r4cz_00_evBoxOk 4 ⟨5655, 5671, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_517 :
    b6r4cz_00_evBoxOk 4 ⟨5671, 5687, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_518 :
    b6r4cz_00_evBoxOk 4 ⟨5687, 5703, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_519 :
    b6r4cz_00_evBoxOk 4 ⟨5703, 5719, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_520 :
    b6r4cz_00_evBoxOk 4 ⟨5719, 5735, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_521 :
    b6r4cz_00_evBoxOk 4 ⟨5735, 5751, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_522 :
    b6r4cz_00_evBoxOk 4 ⟨5751, 5767, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_523 :
    b6r4cz_00_evBoxOk 4 ⟨5767, 5783, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_524 :
    b6r4cz_00_evBoxOk 4 ⟨5783, 5799, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_525 :
    b6r4cz_00_evBoxOk 4 ⟨5799, 5831, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_526 :
    b6r4cz_00_evBoxOk 4 ⟨5831, 5863, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_527 :
    b6r4cz_00_evBoxOk 4 ⟨5863, 5895, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_528 :
    b6r4cz_00_evBoxOk 4 ⟨5895, 5927, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_529 :
    b6r4cz_00_evBoxOk 4 ⟨5927, 5959, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_530 :
    b6r4cz_00_evBoxOk 4 ⟨5959, 5991, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_531 :
    b6r4cz_00_evBoxOk 4 ⟨5991, 6023, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_532 :
    b6r4cz_00_evBoxOk 4 ⟨6023, 6055, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_533 :
    b6r4cz_00_evBoxOk 4 ⟨6055, 6087, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_534 :
    b6r4cz_00_evBoxOk 4 ⟨6087, 6119, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_535 :
    b6r4cz_00_evBoxOk 4 ⟨6119, 6151, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_536 :
    b6r4cz_00_evBoxOk 4 ⟨6151, 6183, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_537 :
    b6r4cz_00_evBoxOk 4 ⟨6183, 6215, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_538 :
    b6r4cz_00_evBoxOk 4 ⟨6215, 6247, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_539 :
    b6r4cz_00_evBoxOk 4 ⟨6247, 6279, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_540 :
    b6r4cz_00_evBoxOk 4 ⟨6279, 6311, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_541 :
    b6r4cz_00_evBoxOk 4 ⟨6311, 6343, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_542 :
    b6r4cz_00_evBoxOk 4 ⟨6343, 6375, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_543 :
    b6r4cz_00_evBoxOk 4 ⟨6375, 6407, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_544 :
    b6r4cz_00_evBoxOk 4 ⟨6407, 6471, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_545 :
    b6r4cz_00_evBoxOk 4 ⟨6471, 6535, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_546 :
    b6r4cz_00_evBoxOk 4 ⟨6535, 6599, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_547 :
    b6r4cz_00_evBoxOk 4 ⟨6599, 6663, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_548 :
    b6r4cz_00_evBoxOk 4 ⟨6663, 6727, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_549 :
    b6r4cz_00_evBoxOk 4 ⟨6727, 6791, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_550 :
    b6r4cz_00_evBoxOk 4 ⟨6791, 6855, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_551 :
    b6r4cz_00_evBoxOk 4 ⟨6855, 6919, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_552 :
    b6r4cz_00_evBoxOk 4 ⟨6919, 6983, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_553 :
    b6r4cz_00_evBoxOk 4 ⟨6983, 7047, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_554 :
    b6r4cz_00_evBoxOk 4 ⟨7047, 7111, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_555 :
    b6r4cz_00_evBoxOk 4 ⟨7111, 7175, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_556 :
    b6r4cz_00_evBoxOk 4 ⟨7175, 7239, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_557 :
    b6r4cz_00_evBoxOk 4 ⟨7239, 7303, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_558 :
    b6r4cz_00_evBoxOk 4 ⟨7303, 7367, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_559 :
    b6r4cz_00_evBoxOk 4 ⟨7367, 7431, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_560 :
    b6r4cz_00_evBoxOk 4 ⟨7431, 7495, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_561 :
    b6r4cz_00_evBoxOk 4 ⟨7495, 7559, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_562 :
    b6r4cz_00_evBoxOk 4 ⟨7559, 7687, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_563 :
    b6r4cz_00_evBoxOk 4 ⟨7687, 7815, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_564 :
    b6r4cz_00_evBoxOk 4 ⟨7815, 7943, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_565 :
    b6r4cz_00_evBoxOk 4 ⟨7943, 8071, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_566 :
    b6r4cz_00_evBoxOk 4 ⟨8071, 8199, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_567 :
    b6r4cz_00_evBoxOk 4 ⟨8199, 8327, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_568 :
    b6r4cz_00_evBoxOk 4 ⟨8327, 8455, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_569 :
    b6r4cz_00_evBoxOk 4 ⟨8455, 8583, 512, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_570 :
    b6r4cz_00_evBoxOk 4 ⟨8583, 8711, 512, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_571 :
    b6r4cz_00_evBoxOk 4 ⟨8711, 8839, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_572 :
    b6r4cz_00_evBoxOk 4 ⟨8839, 8967, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_573 :
    b6r4cz_00_evBoxOk 4 ⟨8967, 9095, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_574 :
    b6r4cz_00_evBoxOk 4 ⟨9095, 9223, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_575 :
    b6r4cz_00_evBoxOk 4 ⟨9223, 9351, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_576 :
    b6r4cz_00_evBoxOk 4 ⟨9351, 9479, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_577 :
    b6r4cz_00_evBoxOk 4 ⟨9479, 9607, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_578 :
    b6r4cz_00_evBoxOk 4 ⟨9607, 9735, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_579 :
    b6r4cz_00_evBoxOk 4 ⟨9735, 9863, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_580 :
    b6r4cz_00_evBoxOk 4 ⟨9863, 10119, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_581 :
    b6r4cz_00_evBoxOk 4 ⟨10119, 10375, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_582 :
    b6r4cz_00_evBoxOk 4 ⟨10375, 10631, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_583 :
    b6r4cz_00_evBoxOk 4 ⟨10631, 10887, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_584 :
    b6r4cz_00_evBoxOk 4 ⟨10887, 11143, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_585 :
    b6r4cz_00_evBoxOk 4 ⟨11143, 11399, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_586 :
    b6r4cz_00_evBoxOk 4 ⟨11399, 11655, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_587 :
    b6r4cz_00_evBoxOk 4 ⟨11655, 11911, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_588 :
    b6r4cz_00_evBoxOk 4 ⟨11911, 12167, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_589 :
    b6r4cz_00_evBoxOk 4 ⟨12167, 12423, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_590 :
    b6r4cz_00_evBoxOk 4 ⟨12423, 12679, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_591 :
    b6r4cz_00_evBoxOk 4 ⟨12679, 12935, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_592 :
    b6r4cz_00_evBoxOk 4 ⟨12935, 13191, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_593 :
    b6r4cz_00_evBoxOk 4 ⟨13191, 13447, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_594 :
    b6r4cz_00_evBoxOk 4 ⟨13447, 13703, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_595 :
    b6r4cz_00_evBoxOk 4 ⟨13703, 13959, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_596 :
    b6r4cz_00_evBoxOk 4 ⟨13959, 14215, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_597 :
    b6r4cz_00_evBoxOk 4 ⟨14215, 14471, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_598 :
    b6r4cz_00_evBoxOk 4 ⟨14471, 14727, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_599 :
    b6r4cz_00_evBoxOk 4 ⟨14727, 15239, 512, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_600 :
    b6r4cz_00_evBoxOk 4 ⟨15239, 15751, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_601 :
    b6r4cz_00_evBoxOk 4 ⟨15751, 16263, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_602 :
    b6r4cz_00_evBoxOk 4 ⟨16263, 16775, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_603 :
    b6r4cz_00_evBoxOk 4 ⟨16775, 17287, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_604 :
    b6r4cz_00_evBoxOk 4 ⟨17287, 17799, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_605 :
    b6r4cz_00_evBoxOk 4 ⟨17799, 18311, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_606 :
    b6r4cz_00_evBoxOk 4 ⟨18311, 18823, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_607 :
    b6r4cz_00_evBoxOk 4 ⟨18823, 19335, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_608 :
    b6r4cz_00_evBoxOk 4 ⟨19335, 19847, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_609 :
    b6r4cz_00_evBoxOk 4 ⟨19847, 20359, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_610 :
    b6r4cz_00_evBoxOk 4 ⟨20359, 20871, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_611 :
    b6r4cz_00_evBoxOk 4 ⟨20871, 21383, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_612 :
    b6r4cz_00_evBoxOk 4 ⟨21383, 21895, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_613 :
    b6r4cz_00_evBoxOk 4 ⟨21895, 22407, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_614 :
    b6r4cz_00_evBoxOk 4 ⟨22407, 22919, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_615 :
    b6r4cz_00_evBoxOk 4 ⟨22919, 23431, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_616 :
    b6r4cz_00_evBoxOk 4 ⟨23431, 23943, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_617 :
    b6r4cz_00_evBoxOk 4 ⟨23943, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      2791 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      5 1 (b6r4cz_00_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_59 <|
  hr
private theorem b6r4cz_00_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      3229 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      2791 512 (b6r4cz_00_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_119 <|
  hr
private theorem b6r4cz_00_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      3749 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      3229 512 (b6r4cz_00_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_179 <|
  hr
private theorem b6r4cz_00_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      3943 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      3749 512 (b6r4cz_00_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_239 <|
  hr
private theorem b6r4cz_00_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      4183 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      3943 512 (b6r4cz_00_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_299 <|
  hr
private theorem b6r4cz_00_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      4515 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      4183 512 (b6r4cz_00_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_359 <|
  hr
private theorem b6r4cz_00_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      4995 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      4515 512 (b6r4cz_00_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_419 <|
  hr
private theorem b6r4cz_00_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      5311 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      4995 512 (b6r4cz_00_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_479 <|
  hr
private theorem b6r4cz_00_ev4_ok_s8 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      6279 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      5311 512 (b6r4cz_00_ev4_boxes_c8 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_521 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_522 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_523 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_524 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_525 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_526 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_527 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_528 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_529 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_530 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_531 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_532 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_533 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_534 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_535 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_536 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_537 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_538 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_539 <|
  hr
private theorem b6r4cz_00_ev4_ok_s9 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      15239 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      6279 512 (b6r4cz_00_ev4_boxes_c9 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_540 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_541 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_542 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_543 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_544 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_545 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_546 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_547 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_548 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_549 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_550 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_551 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_552 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_553 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_554 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_555 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_556 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_557 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_558 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_559 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_560 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_561 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_562 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_563 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_564 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_565 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_566 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_567 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_568 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_569 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_570 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_571 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_572 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_573 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_574 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_575 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_576 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_577 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_578 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_579 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_580 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_581 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_582 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_583 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_584 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_585 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_586 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_587 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_588 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_589 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_590 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_591 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_592 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_593 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_594 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_595 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_596 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_597 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_598 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_599 <|
  hr
private theorem b6r4cz_00_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      15239 512 b6r4cz_00_ev4_boxes_c10 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_600 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_601 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_602 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_603 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_604 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_605 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_606 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_607 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_608 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_609 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_610 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_611 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_612 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_613 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_614 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_615 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_616 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev4_617 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r4cz_00_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      4 48 1
      5 1 b6r4cz_00_ev4_boxes = true :=
  b6r4cz_00_ev4_ok_s0 <|
  b6r4cz_00_ev4_ok_s1 <|
  b6r4cz_00_ev4_ok_s2 <|
  b6r4cz_00_ev4_ok_s3 <|
  b6r4cz_00_ev4_ok_s4 <|
  b6r4cz_00_ev4_ok_s5 <|
  b6r4cz_00_ev4_ok_s6 <|
  b6r4cz_00_ev4_ok_s7 <|
  b6r4cz_00_ev4_ok_s8 <|
  b6r4cz_00_ev4_ok_s9 <|
  b6r4cz_00_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
