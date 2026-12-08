/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Core

/-!
# Single Spin Chunk 3 for `[0.5120, 0.5125] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS50` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS50_sp8_0 :
    ltS50_boxOk 8 ⟨2304, 2305, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_1 :
    ltS50_boxOk 8 ⟨2305, 2307, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_2 :
    ltS50_boxOk 8 ⟨2307, 2309, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_3 :
    ltS50_boxOk 8 ⟨2309, 2311, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_4 :
    ltS50_boxOk 8 ⟨2311, 2313, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_5 :
    ltS50_boxOk 8 ⟨2313, 2317, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_6 :
    ltS50_boxOk 8 ⟨2317, 2321, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_7 :
    ltS50_boxOk 8 ⟨2321, 2325, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_8 :
    ltS50_boxOk 8 ⟨2325, 2329, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_9 :
    ltS50_boxOk 8 ⟨2329, 2333, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_10 :
    ltS50_boxOk 8 ⟨2333, 2337, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_11 :
    ltS50_boxOk 8 ⟨2337, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_12 :
    ltS50_boxOk 8 ⟨2341, 2345, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_13 :
    ltS50_boxOk 8 ⟨2345, 2349, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_14 :
    ltS50_boxOk 8 ⟨2349, 2353, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_15 :
    ltS50_boxOk 8 ⟨2353, 2357, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_16 :
    ltS50_boxOk 8 ⟨2357, 2365, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_17 :
    ltS50_boxOk 8 ⟨2365, 2373, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_18 :
    ltS50_boxOk 8 ⟨2373, 2381, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_19 :
    ltS50_boxOk 8 ⟨2381, 2389, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_20 :
    ltS50_boxOk 8 ⟨2389, 2397, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_21 :
    ltS50_boxOk 8 ⟨2397, 2405, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_22 :
    ltS50_boxOk 8 ⟨2405, 2413, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_23 :
    ltS50_boxOk 8 ⟨2413, 2421, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_24 :
    ltS50_boxOk 8 ⟨2421, 2429, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_25 :
    ltS50_boxOk 8 ⟨2429, 2437, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_26 :
    ltS50_boxOk 8 ⟨2437, 2445, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_27 :
    ltS50_boxOk 8 ⟨2445, 2453, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_28 :
    ltS50_boxOk 8 ⟨2453, 2461, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_29 :
    ltS50_boxOk 8 ⟨2461, 2469, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_30 :
    ltS50_boxOk 8 ⟨2469, 2477, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_31 :
    ltS50_boxOk 8 ⟨2477, 2485, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_32 :
    ltS50_boxOk 8 ⟨2485, 2493, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_33 :
    ltS50_boxOk 8 ⟨2493, 2501, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_34 :
    ltS50_boxOk 8 ⟨2501, 2509, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_35 :
    ltS50_boxOk 8 ⟨2509, 2517, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_36 :
    ltS50_boxOk 8 ⟨2517, 2525, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_37 :
    ltS50_boxOk 8 ⟨2525, 2533, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_38 :
    ltS50_boxOk 8 ⟨2533, 2541, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_39 :
    ltS50_boxOk 8 ⟨2541, 2549, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_40 :
    ltS50_boxOk 8 ⟨2549, 2557, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_41 :
    ltS50_boxOk 8 ⟨2557, 2565, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_42 :
    ltS50_boxOk 8 ⟨2565, 2573, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_43 :
    ltS50_boxOk 8 ⟨2573, 2581, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_44 :
    ltS50_boxOk 8 ⟨2581, 2589, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_45 :
    ltS50_boxOk 8 ⟨2589, 2597, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_46 :
    ltS50_boxOk 8 ⟨2597, 2605, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_47 :
    ltS50_boxOk 8 ⟨2605, 2613, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_48 :
    ltS50_boxOk 8 ⟨2613, 2621, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_49 :
    ltS50_boxOk 8 ⟨2621, 2629, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_50 :
    ltS50_boxOk 8 ⟨2629, 2637, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_51 :
    ltS50_boxOk 8 ⟨2637, 2645, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_52 :
    ltS50_boxOk 8 ⟨2645, 2653, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_53 :
    ltS50_boxOk 8 ⟨2653, 2661, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_54 :
    ltS50_boxOk 8 ⟨2661, 2669, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_55 :
    ltS50_boxOk 8 ⟨2669, 2677, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_56 :
    ltS50_boxOk 8 ⟨2677, 2685, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_57 :
    ltS50_boxOk 8 ⟨2685, 2693, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_58 :
    ltS50_boxOk 8 ⟨2693, 2701, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_59 :
    ltS50_boxOk 8 ⟨2701, 2709, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_60 :
    ltS50_boxOk 8 ⟨2709, 2717, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_61 :
    ltS50_boxOk 8 ⟨2717, 2725, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_62 :
    ltS50_boxOk 8 ⟨2725, 2733, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_63 :
    ltS50_boxOk 8 ⟨2733, 2741, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_64 :
    ltS50_boxOk 8 ⟨2741, 2749, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_65 :
    ltS50_boxOk 8 ⟨2749, 2757, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_66 :
    ltS50_boxOk 8 ⟨2757, 2765, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_67 :
    ltS50_boxOk 8 ⟨2765, 2773, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_68 :
    ltS50_boxOk 8 ⟨2773, 2781, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_69 :
    ltS50_boxOk 8 ⟨2781, 2789, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_70 :
    ltS50_boxOk 8 ⟨2789, 2797, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_71 :
    ltS50_boxOk 8 ⟨2797, 2805, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_72 :
    ltS50_boxOk 8 ⟨2805, 2813, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_73 :
    ltS50_boxOk 8 ⟨2813, 2821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_74 :
    ltS50_boxOk 8 ⟨2821, 2829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_75 :
    ltS50_boxOk 8 ⟨2829, 2837, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_76 :
    ltS50_boxOk 8 ⟨2837, 2845, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_77 :
    ltS50_boxOk 8 ⟨2845, 2853, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_78 :
    ltS50_boxOk 8 ⟨2853, 2861, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_79 :
    ltS50_boxOk 8 ⟨2861, 2869, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_80 :
    ltS50_boxOk 8 ⟨2869, 2877, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_81 :
    ltS50_boxOk 8 ⟨2877, 2885, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_82 :
    ltS50_boxOk 8 ⟨2885, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_83 :
    ltS50_boxOk 8 ⟨2893, 2901, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_84 :
    ltS50_boxOk 8 ⟨2901, 2909, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_85 :
    ltS50_boxOk 8 ⟨2909, 2917, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_86 :
    ltS50_boxOk 8 ⟨2917, 2925, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_87 :
    ltS50_boxOk 8 ⟨2925, 2933, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_88 :
    ltS50_boxOk 8 ⟨2933, 2941, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_89 :
    ltS50_boxOk 8 ⟨2941, 2949, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_90 :
    ltS50_boxOk 8 ⟨2949, 2957, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_91 :
    ltS50_boxOk 8 ⟨2957, 2965, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_92 :
    ltS50_boxOk 8 ⟨2965, 2973, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_93 :
    ltS50_boxOk 8 ⟨2973, 2981, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_94 :
    ltS50_boxOk 8 ⟨2981, 2997, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_95 :
    ltS50_boxOk 8 ⟨2997, 3013, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_96 :
    ltS50_boxOk 8 ⟨3013, 3029, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_97 :
    ltS50_boxOk 8 ⟨3029, 3045, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_98 :
    ltS50_boxOk 8 ⟨3045, 3061, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_99 :
    ltS50_boxOk 8 ⟨3061, 3077, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_100 :
    ltS50_boxOk 8 ⟨3077, 3093, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_101 :
    ltS50_boxOk 8 ⟨3093, 3109, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_102 :
    ltS50_boxOk 8 ⟨3109, 3125, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_103 :
    ltS50_boxOk 8 ⟨3125, 3141, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_104 :
    ltS50_boxOk 8 ⟨3141, 3157, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_105 :
    ltS50_boxOk 8 ⟨3157, 3173, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_106 :
    ltS50_boxOk 8 ⟨3173, 3189, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_107 :
    ltS50_boxOk 8 ⟨3189, 3205, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_108 :
    ltS50_boxOk 8 ⟨3205, 3221, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_109 :
    ltS50_boxOk 8 ⟨3221, 3253, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_110 :
    ltS50_boxOk 8 ⟨3253, 3285, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_111 :
    ltS50_boxOk 8 ⟨3285, 3317, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_112 :
    ltS50_boxOk 8 ⟨3317, 3349, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_113 :
    ltS50_boxOk 8 ⟨3349, 3381, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_114 :
    ltS50_boxOk 8 ⟨3381, 3413, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_115 :
    ltS50_boxOk 8 ⟨3413, 3445, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_116 :
    ltS50_boxOk 8 ⟨3445, 3477, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_117 :
    ltS50_boxOk 8 ⟨3477, 3509, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_118 :
    ltS50_boxOk 8 ⟨3509, 3541, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_119 :
    ltS50_boxOk 8 ⟨3541, 3573, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_120 :
    ltS50_boxOk 8 ⟨3573, 3605, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_121 :
    ltS50_boxOk 8 ⟨3605, 3637, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_122 :
    ltS50_boxOk 8 ⟨3637, 3669, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_123 :
    ltS50_boxOk 8 ⟨3669, 3733, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_124 :
    ltS50_boxOk 8 ⟨3733, 3797, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_125 :
    ltS50_boxOk 8 ⟨3797, 3861, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_126 :
    ltS50_boxOk 8 ⟨3861, 3925, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_127 :
    ltS50_boxOk 8 ⟨3925, 3989, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_128 :
    ltS50_boxOk 8 ⟨3989, 4053, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_129 :
    ltS50_boxOk 8 ⟨4053, 4117, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_130 :
    ltS50_boxOk 8 ⟨4117, 4181, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_131 :
    ltS50_boxOk 8 ⟨4181, 4245, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_132 :
    ltS50_boxOk 8 ⟨4245, 4309, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_133 :
    ltS50_boxOk 8 ⟨4309, 4373, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_134 :
    ltS50_boxOk 8 ⟨4373, 4437, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_135 :
    ltS50_boxOk 8 ⟨4437, 4565, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_136 :
    ltS50_boxOk 8 ⟨4565, 4693, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_137 :
    ltS50_boxOk 8 ⟨4693, 4821, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_138 :
    ltS50_boxOk 8 ⟨4821, 4949, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_139 :
    ltS50_boxOk 8 ⟨4949, 5077, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_140 :
    ltS50_boxOk 8 ⟨5077, 5205, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_141 :
    ltS50_boxOk 8 ⟨5205, 5333, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_142 :
    ltS50_boxOk 8 ⟨5333, 5461, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_143 :
    ltS50_boxOk 8 ⟨5461, 5589, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_144 :
    ltS50_boxOk 8 ⟨5589, 5717, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_145 :
    ltS50_boxOk 8 ⟨5717, 5845, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_146 :
    ltS50_boxOk 8 ⟨5845, 5973, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_147 :
    ltS50_boxOk 8 ⟨5973, 6229, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_148 :
    ltS50_boxOk 8 ⟨6229, 6485, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_149 :
    ltS50_boxOk 8 ⟨6485, 6741, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_150 :
    ltS50_boxOk 8 ⟨6741, 6997, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_151 :
    ltS50_boxOk 8 ⟨6997, 7253, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_152 :
    ltS50_boxOk 8 ⟨7253, 7509, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_153 :
    ltS50_boxOk 8 ⟨7509, 7765, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_154 :
    ltS50_boxOk 8 ⟨7765, 8021, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_155 :
    ltS50_boxOk 8 ⟨8021, 8277, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_156 :
    ltS50_boxOk 8 ⟨8277, 8533, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_157 :
    ltS50_boxOk 8 ⟨8533, 8789, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_158 :
    ltS50_boxOk 8 ⟨8789, 9301, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_159 :
    ltS50_boxOk 8 ⟨9301, 9813, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_160 :
    ltS50_boxOk 8 ⟨9813, 10325, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_161 :
    ltS50_boxOk 8 ⟨10325, 10837, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_162 :
    ltS50_boxOk 8 ⟨10837, 11349, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_163 :
    ltS50_boxOk 8 ⟨11349, 11861, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_164 :
    ltS50_boxOk 8 ⟨11861, 12373, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_165 :
    ltS50_boxOk 8 ⟨12373, 12885, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_166 :
    ltS50_boxOk 8 ⟨12885, 13397, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_167 :
    ltS50_boxOk 8 ⟨13397, 13909, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_168 :
    ltS50_boxOk 8 ⟨13909, 14421, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_169 :
    ltS50_boxOk 8 ⟨14421, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      8 60 1
      2709 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      8 60 1
      9 1 (ltS50_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_59 <|
  hr
private theorem ltS50_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      8 60 1
      3573 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      8 60 1
      2709 256 (ltS50_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_119 <|
  hr
private theorem ltS50_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      8 60 1
      3573 256 ltS50_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp8_169 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS50_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      8 60 1
      9 1 ltS50_sp8_boxes = true :=
  ltS50_sp8_ok_s0 <|
  ltS50_sp8_ok_s1 <|
  ltS50_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
