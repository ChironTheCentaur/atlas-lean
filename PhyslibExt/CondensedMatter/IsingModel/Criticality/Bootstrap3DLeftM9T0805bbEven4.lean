/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805bbCore

/-!
# Mixed Even Chunk 4 for `[0.51675,0.517]x[1.3985,1.399]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9t08_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_05bb_ev8_0 :
    m9t08_05bb_evBoxOk 8 ⟨2304, 2305, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_1 :
    m9t08_05bb_evBoxOk 8 ⟨2305, 2306, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_2 :
    m9t08_05bb_evBoxOk 8 ⟨2306, 2307, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_3 :
    m9t08_05bb_evBoxOk 8 ⟨2307, 2308, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_4 :
    m9t08_05bb_evBoxOk 8 ⟨2308, 2309, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_5 :
    m9t08_05bb_evBoxOk 8 ⟨2309, 2310, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_6 :
    m9t08_05bb_evBoxOk 8 ⟨2310, 2311, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_7 :
    m9t08_05bb_evBoxOk 8 ⟨2311, 2313, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_8 :
    m9t08_05bb_evBoxOk 8 ⟨2313, 2315, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_9 :
    m9t08_05bb_evBoxOk 8 ⟨2315, 2317, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_10 :
    m9t08_05bb_evBoxOk 8 ⟨2317, 2319, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_11 :
    m9t08_05bb_evBoxOk 8 ⟨2319, 2321, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_12 :
    m9t08_05bb_evBoxOk 8 ⟨2321, 2325, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_13 :
    m9t08_05bb_evBoxOk 8 ⟨2325, 2329, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_14 :
    m9t08_05bb_evBoxOk 8 ⟨2329, 2333, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_15 :
    m9t08_05bb_evBoxOk 8 ⟨2333, 2337, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_16 :
    m9t08_05bb_evBoxOk 8 ⟨2337, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_17 :
    m9t08_05bb_evBoxOk 8 ⟨2341, 2345, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_18 :
    m9t08_05bb_evBoxOk 8 ⟨2345, 2349, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_19 :
    m9t08_05bb_evBoxOk 8 ⟨2349, 2357, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_20 :
    m9t08_05bb_evBoxOk 8 ⟨2357, 2365, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_21 :
    m9t08_05bb_evBoxOk 8 ⟨2365, 2373, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_22 :
    m9t08_05bb_evBoxOk 8 ⟨2373, 2381, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_23 :
    m9t08_05bb_evBoxOk 8 ⟨2381, 2389, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_24 :
    m9t08_05bb_evBoxOk 8 ⟨2389, 2397, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_25 :
    m9t08_05bb_evBoxOk 8 ⟨2397, 2405, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_26 :
    m9t08_05bb_evBoxOk 8 ⟨2405, 2413, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_27 :
    m9t08_05bb_evBoxOk 8 ⟨2413, 2421, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_28 :
    m9t08_05bb_evBoxOk 8 ⟨2421, 2429, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_29 :
    m9t08_05bb_evBoxOk 8 ⟨2429, 2437, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_30 :
    m9t08_05bb_evBoxOk 8 ⟨2437, 2445, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_31 :
    m9t08_05bb_evBoxOk 8 ⟨2445, 2453, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_32 :
    m9t08_05bb_evBoxOk 8 ⟨2453, 2461, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_33 :
    m9t08_05bb_evBoxOk 8 ⟨2461, 2469, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_34 :
    m9t08_05bb_evBoxOk 8 ⟨2469, 2477, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_35 :
    m9t08_05bb_evBoxOk 8 ⟨2477, 2485, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_36 :
    m9t08_05bb_evBoxOk 8 ⟨2485, 2493, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_37 :
    m9t08_05bb_evBoxOk 8 ⟨2493, 2501, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_38 :
    m9t08_05bb_evBoxOk 8 ⟨2501, 2509, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_39 :
    m9t08_05bb_evBoxOk 8 ⟨2509, 2517, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_40 :
    m9t08_05bb_evBoxOk 8 ⟨2517, 2525, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_41 :
    m9t08_05bb_evBoxOk 8 ⟨2525, 2533, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_42 :
    m9t08_05bb_evBoxOk 8 ⟨2533, 2541, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_43 :
    m9t08_05bb_evBoxOk 8 ⟨2541, 2549, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_44 :
    m9t08_05bb_evBoxOk 8 ⟨2549, 2557, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_45 :
    m9t08_05bb_evBoxOk 8 ⟨2557, 2565, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_46 :
    m9t08_05bb_evBoxOk 8 ⟨2565, 2573, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_47 :
    m9t08_05bb_evBoxOk 8 ⟨2573, 2581, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_48 :
    m9t08_05bb_evBoxOk 8 ⟨2581, 2589, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_49 :
    m9t08_05bb_evBoxOk 8 ⟨2589, 2597, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_50 :
    m9t08_05bb_evBoxOk 8 ⟨2597, 2605, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_51 :
    m9t08_05bb_evBoxOk 8 ⟨2605, 2613, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_52 :
    m9t08_05bb_evBoxOk 8 ⟨2613, 2621, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_53 :
    m9t08_05bb_evBoxOk 8 ⟨2621, 2629, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_54 :
    m9t08_05bb_evBoxOk 8 ⟨2629, 2637, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_55 :
    m9t08_05bb_evBoxOk 8 ⟨2637, 2645, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_56 :
    m9t08_05bb_evBoxOk 8 ⟨2645, 2653, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_57 :
    m9t08_05bb_evBoxOk 8 ⟨2653, 2661, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_58 :
    m9t08_05bb_evBoxOk 8 ⟨2661, 2669, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_59 :
    m9t08_05bb_evBoxOk 8 ⟨2669, 2677, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_60 :
    m9t08_05bb_evBoxOk 8 ⟨2677, 2685, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_61 :
    m9t08_05bb_evBoxOk 8 ⟨2685, 2693, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_62 :
    m9t08_05bb_evBoxOk 8 ⟨2693, 2697, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_63 :
    m9t08_05bb_evBoxOk 8 ⟨2697, 2701, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_64 :
    m9t08_05bb_evBoxOk 8 ⟨2701, 2705, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_65 :
    m9t08_05bb_evBoxOk 8 ⟨2705, 2709, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_66 :
    m9t08_05bb_evBoxOk 8 ⟨2709, 2713, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_67 :
    m9t08_05bb_evBoxOk 8 ⟨2713, 2717, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_68 :
    m9t08_05bb_evBoxOk 8 ⟨2717, 2721, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_69 :
    m9t08_05bb_evBoxOk 8 ⟨2721, 2725, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_70 :
    m9t08_05bb_evBoxOk 8 ⟨2725, 2729, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_71 :
    m9t08_05bb_evBoxOk 8 ⟨2729, 2733, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_72 :
    m9t08_05bb_evBoxOk 8 ⟨2733, 2737, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_73 :
    m9t08_05bb_evBoxOk 8 ⟨2737, 2741, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_74 :
    m9t08_05bb_evBoxOk 8 ⟨2741, 2745, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_75 :
    m9t08_05bb_evBoxOk 8 ⟨2745, 2749, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_76 :
    m9t08_05bb_evBoxOk 8 ⟨2749, 2753, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_77 :
    m9t08_05bb_evBoxOk 8 ⟨2753, 2757, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_78 :
    m9t08_05bb_evBoxOk 8 ⟨2757, 2761, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_79 :
    m9t08_05bb_evBoxOk 8 ⟨2761, 2765, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_80 :
    m9t08_05bb_evBoxOk 8 ⟨2765, 2769, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_81 :
    m9t08_05bb_evBoxOk 8 ⟨2769, 2773, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_82 :
    m9t08_05bb_evBoxOk 8 ⟨2773, 2777, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_83 :
    m9t08_05bb_evBoxOk 8 ⟨2777, 2781, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_84 :
    m9t08_05bb_evBoxOk 8 ⟨2781, 2785, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_85 :
    m9t08_05bb_evBoxOk 8 ⟨2785, 2789, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_86 :
    m9t08_05bb_evBoxOk 8 ⟨2789, 2793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_87 :
    m9t08_05bb_evBoxOk 8 ⟨2793, 2797, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_88 :
    m9t08_05bb_evBoxOk 8 ⟨2797, 2801, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_89 :
    m9t08_05bb_evBoxOk 8 ⟨2801, 2805, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_90 :
    m9t08_05bb_evBoxOk 8 ⟨2805, 2809, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_91 :
    m9t08_05bb_evBoxOk 8 ⟨2809, 2813, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_92 :
    m9t08_05bb_evBoxOk 8 ⟨2813, 2817, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_93 :
    m9t08_05bb_evBoxOk 8 ⟨2817, 2821, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_94 :
    m9t08_05bb_evBoxOk 8 ⟨2821, 2825, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_95 :
    m9t08_05bb_evBoxOk 8 ⟨2825, 2829, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_96 :
    m9t08_05bb_evBoxOk 8 ⟨2829, 2833, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_97 :
    m9t08_05bb_evBoxOk 8 ⟨2833, 2837, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_98 :
    m9t08_05bb_evBoxOk 8 ⟨2837, 2841, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_99 :
    m9t08_05bb_evBoxOk 8 ⟨2841, 2845, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_100 :
    m9t08_05bb_evBoxOk 8 ⟨2845, 2849, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_101 :
    m9t08_05bb_evBoxOk 8 ⟨2849, 2853, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_102 :
    m9t08_05bb_evBoxOk 8 ⟨2853, 2857, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_103 :
    m9t08_05bb_evBoxOk 8 ⟨2857, 2861, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_104 :
    m9t08_05bb_evBoxOk 8 ⟨2861, 2865, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_105 :
    m9t08_05bb_evBoxOk 8 ⟨2865, 2869, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_106 :
    m9t08_05bb_evBoxOk 8 ⟨2869, 2873, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_107 :
    m9t08_05bb_evBoxOk 8 ⟨2873, 2877, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_108 :
    m9t08_05bb_evBoxOk 8 ⟨2877, 2881, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_109 :
    m9t08_05bb_evBoxOk 8 ⟨2881, 2885, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_110 :
    m9t08_05bb_evBoxOk 8 ⟨2885, 2889, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_111 :
    m9t08_05bb_evBoxOk 8 ⟨2889, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_112 :
    m9t08_05bb_evBoxOk 8 ⟨2893, 2897, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_113 :
    m9t08_05bb_evBoxOk 8 ⟨2897, 2901, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_114 :
    m9t08_05bb_evBoxOk 8 ⟨2901, 2909, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_115 :
    m9t08_05bb_evBoxOk 8 ⟨2909, 2917, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_116 :
    m9t08_05bb_evBoxOk 8 ⟨2917, 2925, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_117 :
    m9t08_05bb_evBoxOk 8 ⟨2925, 2933, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_118 :
    m9t08_05bb_evBoxOk 8 ⟨2933, 2941, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_119 :
    m9t08_05bb_evBoxOk 8 ⟨2941, 2949, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_120 :
    m9t08_05bb_evBoxOk 8 ⟨2949, 2957, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_121 :
    m9t08_05bb_evBoxOk 8 ⟨2957, 2965, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_122 :
    m9t08_05bb_evBoxOk 8 ⟨2965, 2973, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_123 :
    m9t08_05bb_evBoxOk 8 ⟨2973, 2981, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_124 :
    m9t08_05bb_evBoxOk 8 ⟨2981, 2989, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_125 :
    m9t08_05bb_evBoxOk 8 ⟨2989, 2997, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_126 :
    m9t08_05bb_evBoxOk 8 ⟨2997, 3005, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_127 :
    m9t08_05bb_evBoxOk 8 ⟨3005, 3013, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_128 :
    m9t08_05bb_evBoxOk 8 ⟨3013, 3021, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_129 :
    m9t08_05bb_evBoxOk 8 ⟨3021, 3029, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_130 :
    m9t08_05bb_evBoxOk 8 ⟨3029, 3037, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_131 :
    m9t08_05bb_evBoxOk 8 ⟨3037, 3045, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_132 :
    m9t08_05bb_evBoxOk 8 ⟨3045, 3053, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_133 :
    m9t08_05bb_evBoxOk 8 ⟨3053, 3061, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_134 :
    m9t08_05bb_evBoxOk 8 ⟨3061, 3069, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_135 :
    m9t08_05bb_evBoxOk 8 ⟨3069, 3077, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_136 :
    m9t08_05bb_evBoxOk 8 ⟨3077, 3085, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_137 :
    m9t08_05bb_evBoxOk 8 ⟨3085, 3093, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_138 :
    m9t08_05bb_evBoxOk 8 ⟨3093, 3109, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_139 :
    m9t08_05bb_evBoxOk 8 ⟨3109, 3125, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_140 :
    m9t08_05bb_evBoxOk 8 ⟨3125, 3141, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_141 :
    m9t08_05bb_evBoxOk 8 ⟨3141, 3157, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_142 :
    m9t08_05bb_evBoxOk 8 ⟨3157, 3173, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_143 :
    m9t08_05bb_evBoxOk 8 ⟨3173, 3189, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_144 :
    m9t08_05bb_evBoxOk 8 ⟨3189, 3205, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_145 :
    m9t08_05bb_evBoxOk 8 ⟨3205, 3221, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_146 :
    m9t08_05bb_evBoxOk 8 ⟨3221, 3237, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_147 :
    m9t08_05bb_evBoxOk 8 ⟨3237, 3253, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_148 :
    m9t08_05bb_evBoxOk 8 ⟨3253, 3269, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_149 :
    m9t08_05bb_evBoxOk 8 ⟨3269, 3285, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_150 :
    m9t08_05bb_evBoxOk 8 ⟨3285, 3301, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_151 :
    m9t08_05bb_evBoxOk 8 ⟨3301, 3317, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_152 :
    m9t08_05bb_evBoxOk 8 ⟨3317, 3333, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_153 :
    m9t08_05bb_evBoxOk 8 ⟨3333, 3349, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_154 :
    m9t08_05bb_evBoxOk 8 ⟨3349, 3365, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_155 :
    m9t08_05bb_evBoxOk 8 ⟨3365, 3381, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_156 :
    m9t08_05bb_evBoxOk 8 ⟨3381, 3397, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_157 :
    m9t08_05bb_evBoxOk 8 ⟨3397, 3413, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_158 :
    m9t08_05bb_evBoxOk 8 ⟨3413, 3429, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_159 :
    m9t08_05bb_evBoxOk 8 ⟨3429, 3445, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_160 :
    m9t08_05bb_evBoxOk 8 ⟨3445, 3477, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_161 :
    m9t08_05bb_evBoxOk 8 ⟨3477, 3509, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_162 :
    m9t08_05bb_evBoxOk 8 ⟨3509, 3541, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_163 :
    m9t08_05bb_evBoxOk 8 ⟨3541, 3573, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_164 :
    m9t08_05bb_evBoxOk 8 ⟨3573, 3605, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_165 :
    m9t08_05bb_evBoxOk 8 ⟨3605, 3637, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_166 :
    m9t08_05bb_evBoxOk 8 ⟨3637, 3669, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_167 :
    m9t08_05bb_evBoxOk 8 ⟨3669, 3701, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_168 :
    m9t08_05bb_evBoxOk 8 ⟨3701, 3733, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_169 :
    m9t08_05bb_evBoxOk 8 ⟨3733, 3765, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_170 :
    m9t08_05bb_evBoxOk 8 ⟨3765, 3797, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_171 :
    m9t08_05bb_evBoxOk 8 ⟨3797, 3829, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_172 :
    m9t08_05bb_evBoxOk 8 ⟨3829, 3861, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_173 :
    m9t08_05bb_evBoxOk 8 ⟨3861, 3893, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_174 :
    m9t08_05bb_evBoxOk 8 ⟨3893, 3925, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_175 :
    m9t08_05bb_evBoxOk 8 ⟨3925, 3957, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_176 :
    m9t08_05bb_evBoxOk 8 ⟨3957, 3989, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_177 :
    m9t08_05bb_evBoxOk 8 ⟨3989, 4021, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_178 :
    m9t08_05bb_evBoxOk 8 ⟨4021, 4053, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_179 :
    m9t08_05bb_evBoxOk 8 ⟨4053, 4085, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_180 :
    m9t08_05bb_evBoxOk 8 ⟨4085, 4117, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_181 :
    m9t08_05bb_evBoxOk 8 ⟨4117, 4149, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_182 :
    m9t08_05bb_evBoxOk 8 ⟨4149, 4213, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_183 :
    m9t08_05bb_evBoxOk 8 ⟨4213, 4277, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_184 :
    m9t08_05bb_evBoxOk 8 ⟨4277, 4341, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_185 :
    m9t08_05bb_evBoxOk 8 ⟨4341, 4405, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_186 :
    m9t08_05bb_evBoxOk 8 ⟨4405, 4469, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_187 :
    m9t08_05bb_evBoxOk 8 ⟨4469, 4533, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_188 :
    m9t08_05bb_evBoxOk 8 ⟨4533, 4597, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_189 :
    m9t08_05bb_evBoxOk 8 ⟨4597, 4661, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_190 :
    m9t08_05bb_evBoxOk 8 ⟨4661, 4725, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_191 :
    m9t08_05bb_evBoxOk 8 ⟨4725, 4789, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_192 :
    m9t08_05bb_evBoxOk 8 ⟨4789, 4853, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_193 :
    m9t08_05bb_evBoxOk 8 ⟨4853, 4917, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_194 :
    m9t08_05bb_evBoxOk 8 ⟨4917, 4981, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_195 :
    m9t08_05bb_evBoxOk 8 ⟨4981, 5045, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_196 :
    m9t08_05bb_evBoxOk 8 ⟨5045, 5109, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_197 :
    m9t08_05bb_evBoxOk 8 ⟨5109, 5173, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_198 :
    m9t08_05bb_evBoxOk 8 ⟨5173, 5301, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_199 :
    m9t08_05bb_evBoxOk 8 ⟨5301, 5429, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_200 :
    m9t08_05bb_evBoxOk 8 ⟨5429, 5557, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_201 :
    m9t08_05bb_evBoxOk 8 ⟨5557, 5685, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_202 :
    m9t08_05bb_evBoxOk 8 ⟨5685, 5813, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_203 :
    m9t08_05bb_evBoxOk 8 ⟨5813, 5941, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_204 :
    m9t08_05bb_evBoxOk 8 ⟨5941, 6069, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_205 :
    m9t08_05bb_evBoxOk 8 ⟨6069, 6197, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_206 :
    m9t08_05bb_evBoxOk 8 ⟨6197, 6325, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_207 :
    m9t08_05bb_evBoxOk 8 ⟨6325, 6453, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_208 :
    m9t08_05bb_evBoxOk 8 ⟨6453, 6581, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_209 :
    m9t08_05bb_evBoxOk 8 ⟨6581, 6709, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_210 :
    m9t08_05bb_evBoxOk 8 ⟨6709, 6837, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_211 :
    m9t08_05bb_evBoxOk 8 ⟨6837, 6965, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_212 :
    m9t08_05bb_evBoxOk 8 ⟨6965, 7221, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_213 :
    m9t08_05bb_evBoxOk 8 ⟨7221, 7477, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_214 :
    m9t08_05bb_evBoxOk 8 ⟨7477, 7733, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_215 :
    m9t08_05bb_evBoxOk 8 ⟨7733, 7989, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_216 :
    m9t08_05bb_evBoxOk 8 ⟨7989, 8245, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_217 :
    m9t08_05bb_evBoxOk 8 ⟨8245, 8501, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_218 :
    m9t08_05bb_evBoxOk 8 ⟨8501, 8757, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_219 :
    m9t08_05bb_evBoxOk 8 ⟨8757, 9013, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_220 :
    m9t08_05bb_evBoxOk 8 ⟨9013, 9269, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_221 :
    m9t08_05bb_evBoxOk 8 ⟨9269, 9525, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_222 :
    m9t08_05bb_evBoxOk 8 ⟨9525, 9781, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_223 :
    m9t08_05bb_evBoxOk 8 ⟨9781, 10037, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_224 :
    m9t08_05bb_evBoxOk 8 ⟨10037, 10293, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_225 :
    m9t08_05bb_evBoxOk 8 ⟨10293, 10549, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_226 :
    m9t08_05bb_evBoxOk 8 ⟨10549, 10805, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_227 :
    m9t08_05bb_evBoxOk 8 ⟨10805, 11061, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_228 :
    m9t08_05bb_evBoxOk 8 ⟨11061, 11317, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_229 :
    m9t08_05bb_evBoxOk 8 ⟨11317, 11829, 256, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_230 :
    m9t08_05bb_evBoxOk 8 ⟨11829, 12341, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_231 :
    m9t08_05bb_evBoxOk 8 ⟨12341, 12853, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_232 :
    m9t08_05bb_evBoxOk 8 ⟨12853, 13365, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_233 :
    m9t08_05bb_evBoxOk 8 ⟨13365, 13877, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_234 :
    m9t08_05bb_evBoxOk 8 ⟨13877, 14389, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_235 :
    m9t08_05bb_evBoxOk 8 ⟨28778, 29749, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_236 :
    m9t08_05bb_evBoxOk 8 ⟨29749, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      8 60 1
      2677 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      8 60 1
      9 1 (m9t08_05bb_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_59 <|
  hr
private theorem m9t08_05bb_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      8 60 1
      2949 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      8 60 1
      2677 256 (m9t08_05bb_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_119 <|
  hr
private theorem m9t08_05bb_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      8 60 1
      4085 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      8 60 1
      2949 256 (m9t08_05bb_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_179 <|
  hr
private theorem m9t08_05bb_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      8 60 1
      4085 256 m9t08_05bb_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev8_236 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t08_05bb_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      8 60 1
      9 1 m9t08_05bb_ev8_boxes = true :=
  m9t08_05bb_ev8_ok_s0 <|
  m9t08_05bb_ev8_ok_s1 <|
  m9t08_05bb_ev8_ok_s2 <|
  m9t08_05bb_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
