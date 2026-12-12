/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS61Core

/-!
# Single Spin Chunk 3 for `[0.51530, 0.51560] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS61` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS61_sp8_0 :
    ltS61_boxOk 8 ⟨2304, 2305, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_1 :
    ltS61_boxOk 8 ⟨2305, 2306, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_2 :
    ltS61_boxOk 8 ⟨2306, 2307, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_3 :
    ltS61_boxOk 8 ⟨2307, 2309, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_4 :
    ltS61_boxOk 8 ⟨2309, 2311, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_5 :
    ltS61_boxOk 8 ⟨2311, 2313, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_6 :
    ltS61_boxOk 8 ⟨2313, 2315, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_7 :
    ltS61_boxOk 8 ⟨2315, 2317, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_8 :
    ltS61_boxOk 8 ⟨2317, 2319, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_9 :
    ltS61_boxOk 8 ⟨2319, 2321, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_10 :
    ltS61_boxOk 8 ⟨2321, 2325, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_11 :
    ltS61_boxOk 8 ⟨2325, 2329, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_12 :
    ltS61_boxOk 8 ⟨2329, 2333, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_13 :
    ltS61_boxOk 8 ⟨2333, 2337, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_14 :
    ltS61_boxOk 8 ⟨2337, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_15 :
    ltS61_boxOk 8 ⟨2341, 2345, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_16 :
    ltS61_boxOk 8 ⟨2345, 2349, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_17 :
    ltS61_boxOk 8 ⟨2349, 2353, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_18 :
    ltS61_boxOk 8 ⟨2353, 2357, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_19 :
    ltS61_boxOk 8 ⟨2357, 2361, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_20 :
    ltS61_boxOk 8 ⟨2361, 2365, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_21 :
    ltS61_boxOk 8 ⟨2365, 2369, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_22 :
    ltS61_boxOk 8 ⟨2369, 2373, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_23 :
    ltS61_boxOk 8 ⟨2373, 2377, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_24 :
    ltS61_boxOk 8 ⟨2377, 2381, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_25 :
    ltS61_boxOk 8 ⟨2381, 2385, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_26 :
    ltS61_boxOk 8 ⟨2385, 2389, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_27 :
    ltS61_boxOk 8 ⟨2389, 2397, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_28 :
    ltS61_boxOk 8 ⟨2397, 2405, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_29 :
    ltS61_boxOk 8 ⟨2405, 2413, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_30 :
    ltS61_boxOk 8 ⟨2413, 2421, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_31 :
    ltS61_boxOk 8 ⟨2421, 2429, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_32 :
    ltS61_boxOk 8 ⟨2429, 2437, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_33 :
    ltS61_boxOk 8 ⟨2437, 2445, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_34 :
    ltS61_boxOk 8 ⟨2445, 2453, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_35 :
    ltS61_boxOk 8 ⟨2453, 2461, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_36 :
    ltS61_boxOk 8 ⟨2461, 2469, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_37 :
    ltS61_boxOk 8 ⟨2469, 2477, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_38 :
    ltS61_boxOk 8 ⟨2477, 2485, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_39 :
    ltS61_boxOk 8 ⟨2485, 2493, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_40 :
    ltS61_boxOk 8 ⟨2493, 2501, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_41 :
    ltS61_boxOk 8 ⟨2501, 2509, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_42 :
    ltS61_boxOk 8 ⟨2509, 2517, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_43 :
    ltS61_boxOk 8 ⟨2517, 2525, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_44 :
    ltS61_boxOk 8 ⟨2525, 2533, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_45 :
    ltS61_boxOk 8 ⟨2533, 2541, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_46 :
    ltS61_boxOk 8 ⟨2541, 2549, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_47 :
    ltS61_boxOk 8 ⟨2549, 2557, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_48 :
    ltS61_boxOk 8 ⟨2557, 2565, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_49 :
    ltS61_boxOk 8 ⟨2565, 2573, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_50 :
    ltS61_boxOk 8 ⟨2573, 2581, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_51 :
    ltS61_boxOk 8 ⟨2581, 2589, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_52 :
    ltS61_boxOk 8 ⟨2589, 2597, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_53 :
    ltS61_boxOk 8 ⟨2597, 2605, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_54 :
    ltS61_boxOk 8 ⟨2605, 2613, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_55 :
    ltS61_boxOk 8 ⟨2613, 2621, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_56 :
    ltS61_boxOk 8 ⟨2621, 2629, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_57 :
    ltS61_boxOk 8 ⟨2629, 2637, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_58 :
    ltS61_boxOk 8 ⟨2637, 2645, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_59 :
    ltS61_boxOk 8 ⟨2645, 2653, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_60 :
    ltS61_boxOk 8 ⟨2653, 2661, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_61 :
    ltS61_boxOk 8 ⟨2661, 2669, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_62 :
    ltS61_boxOk 8 ⟨2669, 2677, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_63 :
    ltS61_boxOk 8 ⟨2677, 2685, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_64 :
    ltS61_boxOk 8 ⟨2685, 2693, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_65 :
    ltS61_boxOk 8 ⟨2693, 2701, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_66 :
    ltS61_boxOk 8 ⟨2701, 2709, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_67 :
    ltS61_boxOk 8 ⟨2709, 2713, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_68 :
    ltS61_boxOk 8 ⟨2713, 2717, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_69 :
    ltS61_boxOk 8 ⟨2717, 2721, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_70 :
    ltS61_boxOk 8 ⟨2721, 2725, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_71 :
    ltS61_boxOk 8 ⟨2725, 2729, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_72 :
    ltS61_boxOk 8 ⟨2729, 2733, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_73 :
    ltS61_boxOk 8 ⟨2733, 2737, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_74 :
    ltS61_boxOk 8 ⟨2737, 2741, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_75 :
    ltS61_boxOk 8 ⟨2741, 2745, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_76 :
    ltS61_boxOk 8 ⟨2745, 2749, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_77 :
    ltS61_boxOk 8 ⟨2749, 2753, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_78 :
    ltS61_boxOk 8 ⟨2753, 2757, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_79 :
    ltS61_boxOk 8 ⟨2757, 2761, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_80 :
    ltS61_boxOk 8 ⟨2761, 2765, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_81 :
    ltS61_boxOk 8 ⟨2765, 2769, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_82 :
    ltS61_boxOk 8 ⟨2769, 2773, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_83 :
    ltS61_boxOk 8 ⟨2773, 2777, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_84 :
    ltS61_boxOk 8 ⟨2777, 2781, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_85 :
    ltS61_boxOk 8 ⟨2781, 2785, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_86 :
    ltS61_boxOk 8 ⟨2785, 2789, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_87 :
    ltS61_boxOk 8 ⟨2789, 2793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_88 :
    ltS61_boxOk 8 ⟨2793, 2797, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_89 :
    ltS61_boxOk 8 ⟨2797, 2801, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_90 :
    ltS61_boxOk 8 ⟨2801, 2805, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_91 :
    ltS61_boxOk 8 ⟨2805, 2809, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_92 :
    ltS61_boxOk 8 ⟨2809, 2813, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_93 :
    ltS61_boxOk 8 ⟨2813, 2817, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_94 :
    ltS61_boxOk 8 ⟨2817, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_95 :
    ltS61_boxOk 8 ⟨2821, 2825, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_96 :
    ltS61_boxOk 8 ⟨2825, 2829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_97 :
    ltS61_boxOk 8 ⟨2829, 2833, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_98 :
    ltS61_boxOk 8 ⟨2833, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_99 :
    ltS61_boxOk 8 ⟨2837, 2841, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_100 :
    ltS61_boxOk 8 ⟨2841, 2845, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_101 :
    ltS61_boxOk 8 ⟨2845, 2849, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_102 :
    ltS61_boxOk 8 ⟨2849, 2853, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_103 :
    ltS61_boxOk 8 ⟨2853, 2857, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_104 :
    ltS61_boxOk 8 ⟨2857, 2861, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_105 :
    ltS61_boxOk 8 ⟨2861, 2865, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_106 :
    ltS61_boxOk 8 ⟨2865, 2869, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_107 :
    ltS61_boxOk 8 ⟨2869, 2873, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_108 :
    ltS61_boxOk 8 ⟨2873, 2877, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_109 :
    ltS61_boxOk 8 ⟨2877, 2881, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_110 :
    ltS61_boxOk 8 ⟨2881, 2885, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_111 :
    ltS61_boxOk 8 ⟨2885, 2889, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_112 :
    ltS61_boxOk 8 ⟨2889, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_113 :
    ltS61_boxOk 8 ⟨2893, 2901, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_114 :
    ltS61_boxOk 8 ⟨2901, 2909, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_115 :
    ltS61_boxOk 8 ⟨2909, 2917, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_116 :
    ltS61_boxOk 8 ⟨2917, 2925, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_117 :
    ltS61_boxOk 8 ⟨2925, 2933, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_118 :
    ltS61_boxOk 8 ⟨2933, 2941, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_119 :
    ltS61_boxOk 8 ⟨2941, 2949, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_120 :
    ltS61_boxOk 8 ⟨2949, 2957, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_121 :
    ltS61_boxOk 8 ⟨2957, 2965, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_122 :
    ltS61_boxOk 8 ⟨2965, 2973, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_123 :
    ltS61_boxOk 8 ⟨2973, 2981, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_124 :
    ltS61_boxOk 8 ⟨2981, 2989, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_125 :
    ltS61_boxOk 8 ⟨2989, 2997, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_126 :
    ltS61_boxOk 8 ⟨2997, 3005, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_127 :
    ltS61_boxOk 8 ⟨3005, 3013, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_128 :
    ltS61_boxOk 8 ⟨3013, 3021, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_129 :
    ltS61_boxOk 8 ⟨3021, 3037, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_130 :
    ltS61_boxOk 8 ⟨3037, 3053, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_131 :
    ltS61_boxOk 8 ⟨3053, 3069, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_132 :
    ltS61_boxOk 8 ⟨3069, 3085, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_133 :
    ltS61_boxOk 8 ⟨3085, 3101, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_134 :
    ltS61_boxOk 8 ⟨3101, 3117, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_135 :
    ltS61_boxOk 8 ⟨3117, 3133, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_136 :
    ltS61_boxOk 8 ⟨3133, 3149, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_137 :
    ltS61_boxOk 8 ⟨3149, 3165, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_138 :
    ltS61_boxOk 8 ⟨3165, 3181, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_139 :
    ltS61_boxOk 8 ⟨3181, 3197, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_140 :
    ltS61_boxOk 8 ⟨3197, 3213, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_141 :
    ltS61_boxOk 8 ⟨3213, 3229, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_142 :
    ltS61_boxOk 8 ⟨3229, 3245, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_143 :
    ltS61_boxOk 8 ⟨3245, 3261, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_144 :
    ltS61_boxOk 8 ⟨3261, 3277, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_145 :
    ltS61_boxOk 8 ⟨3277, 3309, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_146 :
    ltS61_boxOk 8 ⟨3309, 3341, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_147 :
    ltS61_boxOk 8 ⟨3341, 3373, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_148 :
    ltS61_boxOk 8 ⟨3373, 3405, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_149 :
    ltS61_boxOk 8 ⟨3405, 3437, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_150 :
    ltS61_boxOk 8 ⟨3437, 3469, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_151 :
    ltS61_boxOk 8 ⟨3469, 3501, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_152 :
    ltS61_boxOk 8 ⟨3501, 3533, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_153 :
    ltS61_boxOk 8 ⟨3533, 3565, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_154 :
    ltS61_boxOk 8 ⟨3565, 3597, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_155 :
    ltS61_boxOk 8 ⟨3597, 3629, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_156 :
    ltS61_boxOk 8 ⟨3629, 3661, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_157 :
    ltS61_boxOk 8 ⟨3661, 3693, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_158 :
    ltS61_boxOk 8 ⟨3693, 3725, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_159 :
    ltS61_boxOk 8 ⟨3725, 3757, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_160 :
    ltS61_boxOk 8 ⟨3757, 3789, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_161 :
    ltS61_boxOk 8 ⟨3789, 3853, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_162 :
    ltS61_boxOk 8 ⟨3853, 3917, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_163 :
    ltS61_boxOk 8 ⟨3917, 3981, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_164 :
    ltS61_boxOk 8 ⟨3981, 4045, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_165 :
    ltS61_boxOk 8 ⟨4045, 4109, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_166 :
    ltS61_boxOk 8 ⟨4109, 4173, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_167 :
    ltS61_boxOk 8 ⟨4173, 4237, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_168 :
    ltS61_boxOk 8 ⟨4237, 4301, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_169 :
    ltS61_boxOk 8 ⟨4301, 4365, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_170 :
    ltS61_boxOk 8 ⟨4365, 4429, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_171 :
    ltS61_boxOk 8 ⟨4429, 4493, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_172 :
    ltS61_boxOk 8 ⟨4493, 4557, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_173 :
    ltS61_boxOk 8 ⟨4557, 4621, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_174 :
    ltS61_boxOk 8 ⟨4621, 4685, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_175 :
    ltS61_boxOk 8 ⟨4685, 4749, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_176 :
    ltS61_boxOk 8 ⟨4749, 4877, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_177 :
    ltS61_boxOk 8 ⟨4877, 5005, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_178 :
    ltS61_boxOk 8 ⟨5005, 5133, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_179 :
    ltS61_boxOk 8 ⟨5133, 5261, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_180 :
    ltS61_boxOk 8 ⟨5261, 5389, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_181 :
    ltS61_boxOk 8 ⟨5389, 5517, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_182 :
    ltS61_boxOk 8 ⟨5517, 5645, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_183 :
    ltS61_boxOk 8 ⟨5645, 5773, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_184 :
    ltS61_boxOk 8 ⟨5773, 5901, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_185 :
    ltS61_boxOk 8 ⟨5901, 6029, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_186 :
    ltS61_boxOk 8 ⟨6029, 6157, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_187 :
    ltS61_boxOk 8 ⟨6157, 6285, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_188 :
    ltS61_boxOk 8 ⟨6285, 6413, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_189 :
    ltS61_boxOk 8 ⟨6413, 6541, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_190 :
    ltS61_boxOk 8 ⟨6541, 6669, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_191 :
    ltS61_boxOk 8 ⟨6669, 6925, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_192 :
    ltS61_boxOk 8 ⟨6925, 7181, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_193 :
    ltS61_boxOk 8 ⟨7181, 7437, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_194 :
    ltS61_boxOk 8 ⟨7437, 7693, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_195 :
    ltS61_boxOk 8 ⟨7693, 7949, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_196 :
    ltS61_boxOk 8 ⟨7949, 8205, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_197 :
    ltS61_boxOk 8 ⟨8205, 8461, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_198 :
    ltS61_boxOk 8 ⟨8461, 8717, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_199 :
    ltS61_boxOk 8 ⟨8717, 8973, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_200 :
    ltS61_boxOk 8 ⟨8973, 9229, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_201 :
    ltS61_boxOk 8 ⟨9229, 9485, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_202 :
    ltS61_boxOk 8 ⟨9485, 9741, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_203 :
    ltS61_boxOk 8 ⟨9741, 9997, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_204 :
    ltS61_boxOk 8 ⟨9997, 10509, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_205 :
    ltS61_boxOk 8 ⟨10509, 11021, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_206 :
    ltS61_boxOk 8 ⟨11021, 11533, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_207 :
    ltS61_boxOk 8 ⟨11533, 12045, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_208 :
    ltS61_boxOk 8 ⟨12045, 12557, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_209 :
    ltS61_boxOk 8 ⟨12557, 13069, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_210 :
    ltS61_boxOk 8 ⟨13069, 13581, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_211 :
    ltS61_boxOk 8 ⟨13581, 14093, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_212 :
    ltS61_boxOk 8 ⟨14093, 14605, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_213 :
    ltS61_boxOk 8 ⟨14605, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp8_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      8 60 1
      2653 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      8 60 1
      9 1 (ltS61_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_59 <|
  hr
private theorem ltS61_sp8_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      8 60 1
      2949 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      8 60 1
      2653 256 (ltS61_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_119 <|
  hr
private theorem ltS61_sp8_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      8 60 1
      5261 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      8 60 1
      2949 256 (ltS61_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_179 <|
  hr
private theorem ltS61_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      8 60 1
      5261 256 ltS61_sp8_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp8_213 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS61_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      8 60 1
      9 1 ltS61_sp8_boxes = true :=
  ltS61_sp8_ok_s0 <|
  ltS61_sp8_ok_s1 <|
  ltS61_sp8_ok_s2 <|
  ltS61_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
