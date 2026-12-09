/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS60Core

/-!
# Single Spin Chunk 3 for `[0.51500, 0.51530] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS60` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS60_sp8_0 :
    ltS60_boxOk 8 ⟨2304, 2305, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_1 :
    ltS60_boxOk 8 ⟨2305, 2306, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_2 :
    ltS60_boxOk 8 ⟨2306, 2307, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_3 :
    ltS60_boxOk 8 ⟨2307, 2309, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_4 :
    ltS60_boxOk 8 ⟨2309, 2311, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_5 :
    ltS60_boxOk 8 ⟨2311, 2313, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_6 :
    ltS60_boxOk 8 ⟨2313, 2315, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_7 :
    ltS60_boxOk 8 ⟨2315, 2317, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_8 :
    ltS60_boxOk 8 ⟨2317, 2319, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_9 :
    ltS60_boxOk 8 ⟨2319, 2321, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_10 :
    ltS60_boxOk 8 ⟨2321, 2325, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_11 :
    ltS60_boxOk 8 ⟨2325, 2329, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_12 :
    ltS60_boxOk 8 ⟨2329, 2333, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_13 :
    ltS60_boxOk 8 ⟨2333, 2337, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_14 :
    ltS60_boxOk 8 ⟨2337, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_15 :
    ltS60_boxOk 8 ⟨2341, 2345, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_16 :
    ltS60_boxOk 8 ⟨2345, 2349, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_17 :
    ltS60_boxOk 8 ⟨2349, 2353, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_18 :
    ltS60_boxOk 8 ⟨2353, 2357, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_19 :
    ltS60_boxOk 8 ⟨2357, 2361, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_20 :
    ltS60_boxOk 8 ⟨2361, 2365, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_21 :
    ltS60_boxOk 8 ⟨2365, 2369, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_22 :
    ltS60_boxOk 8 ⟨2369, 2373, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_23 :
    ltS60_boxOk 8 ⟨2373, 2377, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_24 :
    ltS60_boxOk 8 ⟨2377, 2381, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_25 :
    ltS60_boxOk 8 ⟨2381, 2385, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_26 :
    ltS60_boxOk 8 ⟨2385, 2389, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_27 :
    ltS60_boxOk 8 ⟨2389, 2397, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_28 :
    ltS60_boxOk 8 ⟨2397, 2405, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_29 :
    ltS60_boxOk 8 ⟨2405, 2413, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_30 :
    ltS60_boxOk 8 ⟨2413, 2421, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_31 :
    ltS60_boxOk 8 ⟨2421, 2429, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_32 :
    ltS60_boxOk 8 ⟨2429, 2437, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_33 :
    ltS60_boxOk 8 ⟨2437, 2445, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_34 :
    ltS60_boxOk 8 ⟨2445, 2453, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_35 :
    ltS60_boxOk 8 ⟨2453, 2461, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_36 :
    ltS60_boxOk 8 ⟨2461, 2469, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_37 :
    ltS60_boxOk 8 ⟨2469, 2477, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_38 :
    ltS60_boxOk 8 ⟨2477, 2485, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_39 :
    ltS60_boxOk 8 ⟨2485, 2493, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_40 :
    ltS60_boxOk 8 ⟨2493, 2501, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_41 :
    ltS60_boxOk 8 ⟨2501, 2509, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_42 :
    ltS60_boxOk 8 ⟨2509, 2517, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_43 :
    ltS60_boxOk 8 ⟨2517, 2525, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_44 :
    ltS60_boxOk 8 ⟨2525, 2533, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_45 :
    ltS60_boxOk 8 ⟨2533, 2541, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_46 :
    ltS60_boxOk 8 ⟨2541, 2549, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_47 :
    ltS60_boxOk 8 ⟨2549, 2557, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_48 :
    ltS60_boxOk 8 ⟨2557, 2565, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_49 :
    ltS60_boxOk 8 ⟨2565, 2573, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_50 :
    ltS60_boxOk 8 ⟨2573, 2581, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_51 :
    ltS60_boxOk 8 ⟨2581, 2589, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_52 :
    ltS60_boxOk 8 ⟨2589, 2597, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_53 :
    ltS60_boxOk 8 ⟨2597, 2605, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_54 :
    ltS60_boxOk 8 ⟨2605, 2613, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_55 :
    ltS60_boxOk 8 ⟨2613, 2621, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_56 :
    ltS60_boxOk 8 ⟨2621, 2629, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_57 :
    ltS60_boxOk 8 ⟨2629, 2637, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_58 :
    ltS60_boxOk 8 ⟨2637, 2645, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_59 :
    ltS60_boxOk 8 ⟨2645, 2653, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_60 :
    ltS60_boxOk 8 ⟨2653, 2661, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_61 :
    ltS60_boxOk 8 ⟨2661, 2669, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_62 :
    ltS60_boxOk 8 ⟨2669, 2677, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_63 :
    ltS60_boxOk 8 ⟨2677, 2685, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_64 :
    ltS60_boxOk 8 ⟨2685, 2693, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_65 :
    ltS60_boxOk 8 ⟨2693, 2701, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_66 :
    ltS60_boxOk 8 ⟨2701, 2709, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_67 :
    ltS60_boxOk 8 ⟨2709, 2713, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_68 :
    ltS60_boxOk 8 ⟨2713, 2717, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_69 :
    ltS60_boxOk 8 ⟨2717, 2721, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_70 :
    ltS60_boxOk 8 ⟨2721, 2725, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_71 :
    ltS60_boxOk 8 ⟨2725, 2729, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_72 :
    ltS60_boxOk 8 ⟨2729, 2733, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_73 :
    ltS60_boxOk 8 ⟨2733, 2737, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_74 :
    ltS60_boxOk 8 ⟨2737, 2741, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_75 :
    ltS60_boxOk 8 ⟨2741, 2745, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_76 :
    ltS60_boxOk 8 ⟨2745, 2749, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_77 :
    ltS60_boxOk 8 ⟨2749, 2753, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_78 :
    ltS60_boxOk 8 ⟨2753, 2757, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_79 :
    ltS60_boxOk 8 ⟨2757, 2761, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_80 :
    ltS60_boxOk 8 ⟨2761, 2765, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_81 :
    ltS60_boxOk 8 ⟨2765, 2769, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_82 :
    ltS60_boxOk 8 ⟨2769, 2773, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_83 :
    ltS60_boxOk 8 ⟨2773, 2777, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_84 :
    ltS60_boxOk 8 ⟨2777, 2781, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_85 :
    ltS60_boxOk 8 ⟨2781, 2785, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_86 :
    ltS60_boxOk 8 ⟨2785, 2789, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_87 :
    ltS60_boxOk 8 ⟨2789, 2793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_88 :
    ltS60_boxOk 8 ⟨2793, 2797, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_89 :
    ltS60_boxOk 8 ⟨2797, 2801, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_90 :
    ltS60_boxOk 8 ⟨2801, 2805, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_91 :
    ltS60_boxOk 8 ⟨2805, 2809, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_92 :
    ltS60_boxOk 8 ⟨2809, 2813, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_93 :
    ltS60_boxOk 8 ⟨2813, 2817, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_94 :
    ltS60_boxOk 8 ⟨2817, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_95 :
    ltS60_boxOk 8 ⟨2821, 2825, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_96 :
    ltS60_boxOk 8 ⟨2825, 2829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_97 :
    ltS60_boxOk 8 ⟨2829, 2833, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_98 :
    ltS60_boxOk 8 ⟨2833, 2837, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_99 :
    ltS60_boxOk 8 ⟨2837, 2841, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_100 :
    ltS60_boxOk 8 ⟨2841, 2845, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_101 :
    ltS60_boxOk 8 ⟨2845, 2849, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_102 :
    ltS60_boxOk 8 ⟨2849, 2853, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_103 :
    ltS60_boxOk 8 ⟨2853, 2857, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_104 :
    ltS60_boxOk 8 ⟨2857, 2861, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_105 :
    ltS60_boxOk 8 ⟨2861, 2865, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_106 :
    ltS60_boxOk 8 ⟨2865, 2869, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_107 :
    ltS60_boxOk 8 ⟨2869, 2873, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_108 :
    ltS60_boxOk 8 ⟨2873, 2877, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_109 :
    ltS60_boxOk 8 ⟨2877, 2881, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_110 :
    ltS60_boxOk 8 ⟨2881, 2885, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_111 :
    ltS60_boxOk 8 ⟨2885, 2889, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_112 :
    ltS60_boxOk 8 ⟨2889, 2897, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_113 :
    ltS60_boxOk 8 ⟨2897, 2905, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_114 :
    ltS60_boxOk 8 ⟨2905, 2913, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_115 :
    ltS60_boxOk 8 ⟨2913, 2921, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_116 :
    ltS60_boxOk 8 ⟨2921, 2929, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_117 :
    ltS60_boxOk 8 ⟨2929, 2937, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_118 :
    ltS60_boxOk 8 ⟨2937, 2945, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_119 :
    ltS60_boxOk 8 ⟨2945, 2953, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_120 :
    ltS60_boxOk 8 ⟨2953, 2961, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_121 :
    ltS60_boxOk 8 ⟨2961, 2969, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_122 :
    ltS60_boxOk 8 ⟨2969, 2977, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_123 :
    ltS60_boxOk 8 ⟨2977, 2985, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_124 :
    ltS60_boxOk 8 ⟨2985, 2993, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_125 :
    ltS60_boxOk 8 ⟨2993, 3001, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_126 :
    ltS60_boxOk 8 ⟨3001, 3009, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_127 :
    ltS60_boxOk 8 ⟨3009, 3017, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_128 :
    ltS60_boxOk 8 ⟨3017, 3033, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_129 :
    ltS60_boxOk 8 ⟨3033, 3049, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_130 :
    ltS60_boxOk 8 ⟨3049, 3065, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_131 :
    ltS60_boxOk 8 ⟨3065, 3081, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_132 :
    ltS60_boxOk 8 ⟨3081, 3097, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_133 :
    ltS60_boxOk 8 ⟨3097, 3113, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_134 :
    ltS60_boxOk 8 ⟨3113, 3129, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_135 :
    ltS60_boxOk 8 ⟨3129, 3145, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_136 :
    ltS60_boxOk 8 ⟨3145, 3161, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_137 :
    ltS60_boxOk 8 ⟨3161, 3177, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_138 :
    ltS60_boxOk 8 ⟨3177, 3193, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_139 :
    ltS60_boxOk 8 ⟨3193, 3209, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_140 :
    ltS60_boxOk 8 ⟨3209, 3225, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_141 :
    ltS60_boxOk 8 ⟨3225, 3241, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_142 :
    ltS60_boxOk 8 ⟨3241, 3257, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_143 :
    ltS60_boxOk 8 ⟨3257, 3273, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_144 :
    ltS60_boxOk 8 ⟨3273, 3289, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_145 :
    ltS60_boxOk 8 ⟨3289, 3321, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_146 :
    ltS60_boxOk 8 ⟨3321, 3353, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_147 :
    ltS60_boxOk 8 ⟨3353, 3385, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_148 :
    ltS60_boxOk 8 ⟨3385, 3417, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_149 :
    ltS60_boxOk 8 ⟨3417, 3449, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_150 :
    ltS60_boxOk 8 ⟨3449, 3481, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_151 :
    ltS60_boxOk 8 ⟨3481, 3513, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_152 :
    ltS60_boxOk 8 ⟨3513, 3545, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_153 :
    ltS60_boxOk 8 ⟨3545, 3577, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_154 :
    ltS60_boxOk 8 ⟨3577, 3609, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_155 :
    ltS60_boxOk 8 ⟨3609, 3641, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_156 :
    ltS60_boxOk 8 ⟨3641, 3673, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_157 :
    ltS60_boxOk 8 ⟨3673, 3705, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_158 :
    ltS60_boxOk 8 ⟨3705, 3737, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_159 :
    ltS60_boxOk 8 ⟨3737, 3769, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_160 :
    ltS60_boxOk 8 ⟨3769, 3801, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_161 :
    ltS60_boxOk 8 ⟨3801, 3865, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_162 :
    ltS60_boxOk 8 ⟨3865, 3929, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_163 :
    ltS60_boxOk 8 ⟨3929, 3993, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_164 :
    ltS60_boxOk 8 ⟨3993, 4057, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_165 :
    ltS60_boxOk 8 ⟨4057, 4121, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_166 :
    ltS60_boxOk 8 ⟨4121, 4185, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_167 :
    ltS60_boxOk 8 ⟨4185, 4249, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_168 :
    ltS60_boxOk 8 ⟨4249, 4313, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_169 :
    ltS60_boxOk 8 ⟨4313, 4377, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_170 :
    ltS60_boxOk 8 ⟨4377, 4441, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_171 :
    ltS60_boxOk 8 ⟨4441, 4505, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_172 :
    ltS60_boxOk 8 ⟨4505, 4569, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_173 :
    ltS60_boxOk 8 ⟨4569, 4633, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_174 :
    ltS60_boxOk 8 ⟨4633, 4697, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_175 :
    ltS60_boxOk 8 ⟨4697, 4761, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_176 :
    ltS60_boxOk 8 ⟨4761, 4889, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_177 :
    ltS60_boxOk 8 ⟨4889, 5017, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_178 :
    ltS60_boxOk 8 ⟨5017, 5145, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_179 :
    ltS60_boxOk 8 ⟨5145, 5273, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_180 :
    ltS60_boxOk 8 ⟨5273, 5401, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_181 :
    ltS60_boxOk 8 ⟨5401, 5529, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_182 :
    ltS60_boxOk 8 ⟨5529, 5657, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_183 :
    ltS60_boxOk 8 ⟨5657, 5785, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_184 :
    ltS60_boxOk 8 ⟨5785, 5913, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_185 :
    ltS60_boxOk 8 ⟨5913, 6041, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_186 :
    ltS60_boxOk 8 ⟨6041, 6169, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_187 :
    ltS60_boxOk 8 ⟨6169, 6297, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_188 :
    ltS60_boxOk 8 ⟨6297, 6425, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_189 :
    ltS60_boxOk 8 ⟨6425, 6553, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_190 :
    ltS60_boxOk 8 ⟨6553, 6809, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_191 :
    ltS60_boxOk 8 ⟨6809, 7065, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_192 :
    ltS60_boxOk 8 ⟨7065, 7321, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_193 :
    ltS60_boxOk 8 ⟨7321, 7577, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_194 :
    ltS60_boxOk 8 ⟨7577, 7833, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_195 :
    ltS60_boxOk 8 ⟨7833, 8089, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_196 :
    ltS60_boxOk 8 ⟨8089, 8345, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_197 :
    ltS60_boxOk 8 ⟨8345, 8601, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_198 :
    ltS60_boxOk 8 ⟨8601, 8857, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_199 :
    ltS60_boxOk 8 ⟨8857, 9113, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_200 :
    ltS60_boxOk 8 ⟨9113, 9369, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_201 :
    ltS60_boxOk 8 ⟨9369, 9625, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_202 :
    ltS60_boxOk 8 ⟨9625, 9881, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_203 :
    ltS60_boxOk 8 ⟨9881, 10137, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_204 :
    ltS60_boxOk 8 ⟨10137, 10649, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_205 :
    ltS60_boxOk 8 ⟨10649, 11161, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_206 :
    ltS60_boxOk 8 ⟨11161, 11673, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_207 :
    ltS60_boxOk 8 ⟨11673, 12185, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_208 :
    ltS60_boxOk 8 ⟨12185, 12697, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_209 :
    ltS60_boxOk 8 ⟨12697, 13209, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_210 :
    ltS60_boxOk 8 ⟨13209, 13721, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_211 :
    ltS60_boxOk 8 ⟨13721, 14233, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_212 :
    ltS60_boxOk 8 ⟨14233, 14745, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_213 :
    ltS60_boxOk 8 ⟨14745, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp8_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      8 60 1
      2653 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      8 60 1
      9 1 (ltS60_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_59 <|
  hr
private theorem ltS60_sp8_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      8 60 1
      2953 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      8 60 1
      2653 256 (ltS60_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_119 <|
  hr
private theorem ltS60_sp8_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      8 60 1
      5273 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      8 60 1
      2953 256 (ltS60_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_179 <|
  hr
private theorem ltS60_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      8 60 1
      5273 256 ltS60_sp8_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp8_213 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS60_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      8 60 1
      9 1 ltS60_sp8_boxes = true :=
  ltS60_sp8_ok_s0 <|
  ltS60_sp8_ok_s1 <|
  ltS60_sp8_ok_s2 <|
  ltS60_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
