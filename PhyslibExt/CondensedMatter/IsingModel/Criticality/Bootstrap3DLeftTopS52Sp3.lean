/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS52Core

/-!
# Single Spin Chunk 3 for `[0.5130, 0.5135] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS52` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS52_sp8_0 :
    ltS52_boxOk 8 ⟨2304, 2305, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_1 :
    ltS52_boxOk 8 ⟨2305, 2307, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_2 :
    ltS52_boxOk 8 ⟨2307, 2309, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_3 :
    ltS52_boxOk 8 ⟨2309, 2311, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_4 :
    ltS52_boxOk 8 ⟨2311, 2313, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_5 :
    ltS52_boxOk 8 ⟨2313, 2317, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_6 :
    ltS52_boxOk 8 ⟨2317, 2321, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_7 :
    ltS52_boxOk 8 ⟨2321, 2325, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_8 :
    ltS52_boxOk 8 ⟨2325, 2329, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_9 :
    ltS52_boxOk 8 ⟨2329, 2333, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_10 :
    ltS52_boxOk 8 ⟨2333, 2337, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_11 :
    ltS52_boxOk 8 ⟨2337, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_12 :
    ltS52_boxOk 8 ⟨2341, 2345, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_13 :
    ltS52_boxOk 8 ⟨2345, 2349, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_14 :
    ltS52_boxOk 8 ⟨2349, 2353, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_15 :
    ltS52_boxOk 8 ⟨2353, 2357, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_16 :
    ltS52_boxOk 8 ⟨2357, 2365, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_17 :
    ltS52_boxOk 8 ⟨2365, 2373, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_18 :
    ltS52_boxOk 8 ⟨2373, 2381, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_19 :
    ltS52_boxOk 8 ⟨2381, 2389, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_20 :
    ltS52_boxOk 8 ⟨2389, 2397, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_21 :
    ltS52_boxOk 8 ⟨2397, 2405, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_22 :
    ltS52_boxOk 8 ⟨2405, 2413, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_23 :
    ltS52_boxOk 8 ⟨2413, 2421, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_24 :
    ltS52_boxOk 8 ⟨2421, 2429, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_25 :
    ltS52_boxOk 8 ⟨2429, 2437, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_26 :
    ltS52_boxOk 8 ⟨2437, 2445, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_27 :
    ltS52_boxOk 8 ⟨2445, 2453, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_28 :
    ltS52_boxOk 8 ⟨2453, 2461, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_29 :
    ltS52_boxOk 8 ⟨2461, 2469, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_30 :
    ltS52_boxOk 8 ⟨2469, 2477, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_31 :
    ltS52_boxOk 8 ⟨2477, 2485, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_32 :
    ltS52_boxOk 8 ⟨2485, 2493, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_33 :
    ltS52_boxOk 8 ⟨2493, 2501, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_34 :
    ltS52_boxOk 8 ⟨2501, 2509, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_35 :
    ltS52_boxOk 8 ⟨2509, 2517, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_36 :
    ltS52_boxOk 8 ⟨2517, 2525, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_37 :
    ltS52_boxOk 8 ⟨2525, 2533, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_38 :
    ltS52_boxOk 8 ⟨2533, 2541, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_39 :
    ltS52_boxOk 8 ⟨2541, 2549, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_40 :
    ltS52_boxOk 8 ⟨2549, 2557, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_41 :
    ltS52_boxOk 8 ⟨2557, 2565, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_42 :
    ltS52_boxOk 8 ⟨2565, 2573, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_43 :
    ltS52_boxOk 8 ⟨2573, 2581, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_44 :
    ltS52_boxOk 8 ⟨2581, 2589, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_45 :
    ltS52_boxOk 8 ⟨2589, 2597, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_46 :
    ltS52_boxOk 8 ⟨2597, 2605, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_47 :
    ltS52_boxOk 8 ⟨2605, 2613, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_48 :
    ltS52_boxOk 8 ⟨2613, 2621, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_49 :
    ltS52_boxOk 8 ⟨2621, 2629, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_50 :
    ltS52_boxOk 8 ⟨2629, 2637, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_51 :
    ltS52_boxOk 8 ⟨2637, 2645, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_52 :
    ltS52_boxOk 8 ⟨2645, 2653, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_53 :
    ltS52_boxOk 8 ⟨2653, 2661, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_54 :
    ltS52_boxOk 8 ⟨2661, 2669, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_55 :
    ltS52_boxOk 8 ⟨2669, 2677, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_56 :
    ltS52_boxOk 8 ⟨2677, 2685, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_57 :
    ltS52_boxOk 8 ⟨2685, 2693, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_58 :
    ltS52_boxOk 8 ⟨2693, 2701, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_59 :
    ltS52_boxOk 8 ⟨2701, 2709, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_60 :
    ltS52_boxOk 8 ⟨2709, 2717, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_61 :
    ltS52_boxOk 8 ⟨2717, 2725, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_62 :
    ltS52_boxOk 8 ⟨2725, 2733, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_63 :
    ltS52_boxOk 8 ⟨2733, 2741, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_64 :
    ltS52_boxOk 8 ⟨2741, 2749, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_65 :
    ltS52_boxOk 8 ⟨2749, 2757, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_66 :
    ltS52_boxOk 8 ⟨2757, 2765, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_67 :
    ltS52_boxOk 8 ⟨2765, 2773, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_68 :
    ltS52_boxOk 8 ⟨2773, 2781, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_69 :
    ltS52_boxOk 8 ⟨2781, 2789, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_70 :
    ltS52_boxOk 8 ⟨2789, 2793, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_71 :
    ltS52_boxOk 8 ⟨2793, 2797, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_72 :
    ltS52_boxOk 8 ⟨2797, 2801, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_73 :
    ltS52_boxOk 8 ⟨2801, 2805, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_74 :
    ltS52_boxOk 8 ⟨2805, 2809, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_75 :
    ltS52_boxOk 8 ⟨2809, 2813, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_76 :
    ltS52_boxOk 8 ⟨2813, 2817, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_77 :
    ltS52_boxOk 8 ⟨2817, 2821, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_78 :
    ltS52_boxOk 8 ⟨2821, 2825, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_79 :
    ltS52_boxOk 8 ⟨2825, 2829, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_80 :
    ltS52_boxOk 8 ⟨2829, 2833, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_81 :
    ltS52_boxOk 8 ⟨2833, 2837, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_82 :
    ltS52_boxOk 8 ⟨2837, 2845, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_83 :
    ltS52_boxOk 8 ⟨2845, 2853, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_84 :
    ltS52_boxOk 8 ⟨2853, 2861, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_85 :
    ltS52_boxOk 8 ⟨2861, 2869, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_86 :
    ltS52_boxOk 8 ⟨2869, 2877, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_87 :
    ltS52_boxOk 8 ⟨2877, 2885, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_88 :
    ltS52_boxOk 8 ⟨2885, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_89 :
    ltS52_boxOk 8 ⟨2893, 2901, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_90 :
    ltS52_boxOk 8 ⟨2901, 2909, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_91 :
    ltS52_boxOk 8 ⟨2909, 2917, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_92 :
    ltS52_boxOk 8 ⟨2917, 2925, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_93 :
    ltS52_boxOk 8 ⟨2925, 2933, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_94 :
    ltS52_boxOk 8 ⟨2933, 2941, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_95 :
    ltS52_boxOk 8 ⟨2941, 2949, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_96 :
    ltS52_boxOk 8 ⟨2949, 2957, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_97 :
    ltS52_boxOk 8 ⟨2957, 2965, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_98 :
    ltS52_boxOk 8 ⟨2965, 2973, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_99 :
    ltS52_boxOk 8 ⟨2973, 2981, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_100 :
    ltS52_boxOk 8 ⟨2981, 2989, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_101 :
    ltS52_boxOk 8 ⟨2989, 3005, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_102 :
    ltS52_boxOk 8 ⟨3005, 3021, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_103 :
    ltS52_boxOk 8 ⟨3021, 3037, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_104 :
    ltS52_boxOk 8 ⟨3037, 3053, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_105 :
    ltS52_boxOk 8 ⟨3053, 3069, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_106 :
    ltS52_boxOk 8 ⟨3069, 3085, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_107 :
    ltS52_boxOk 8 ⟨3085, 3101, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_108 :
    ltS52_boxOk 8 ⟨3101, 3117, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_109 :
    ltS52_boxOk 8 ⟨3117, 3133, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_110 :
    ltS52_boxOk 8 ⟨3133, 3149, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_111 :
    ltS52_boxOk 8 ⟨3149, 3165, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_112 :
    ltS52_boxOk 8 ⟨3165, 3181, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_113 :
    ltS52_boxOk 8 ⟨3181, 3197, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_114 :
    ltS52_boxOk 8 ⟨3197, 3213, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_115 :
    ltS52_boxOk 8 ⟨3213, 3245, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_116 :
    ltS52_boxOk 8 ⟨3245, 3277, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_117 :
    ltS52_boxOk 8 ⟨3277, 3309, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_118 :
    ltS52_boxOk 8 ⟨3309, 3341, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_119 :
    ltS52_boxOk 8 ⟨3341, 3373, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_120 :
    ltS52_boxOk 8 ⟨3373, 3405, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_121 :
    ltS52_boxOk 8 ⟨3405, 3437, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_122 :
    ltS52_boxOk 8 ⟨3437, 3469, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_123 :
    ltS52_boxOk 8 ⟨3469, 3501, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_124 :
    ltS52_boxOk 8 ⟨3501, 3533, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_125 :
    ltS52_boxOk 8 ⟨3533, 3565, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_126 :
    ltS52_boxOk 8 ⟨3565, 3597, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_127 :
    ltS52_boxOk 8 ⟨3597, 3629, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_128 :
    ltS52_boxOk 8 ⟨3629, 3661, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_129 :
    ltS52_boxOk 8 ⟨3661, 3725, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_130 :
    ltS52_boxOk 8 ⟨3725, 3789, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_131 :
    ltS52_boxOk 8 ⟨3789, 3853, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_132 :
    ltS52_boxOk 8 ⟨3853, 3917, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_133 :
    ltS52_boxOk 8 ⟨3917, 3981, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_134 :
    ltS52_boxOk 8 ⟨3981, 4045, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_135 :
    ltS52_boxOk 8 ⟨4045, 4109, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_136 :
    ltS52_boxOk 8 ⟨4109, 4173, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_137 :
    ltS52_boxOk 8 ⟨4173, 4237, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_138 :
    ltS52_boxOk 8 ⟨4237, 4301, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_139 :
    ltS52_boxOk 8 ⟨4301, 4365, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_140 :
    ltS52_boxOk 8 ⟨4365, 4429, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_141 :
    ltS52_boxOk 8 ⟨4429, 4493, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_142 :
    ltS52_boxOk 8 ⟨4493, 4621, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_143 :
    ltS52_boxOk 8 ⟨4621, 4749, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_144 :
    ltS52_boxOk 8 ⟨4749, 4877, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_145 :
    ltS52_boxOk 8 ⟨4877, 5005, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_146 :
    ltS52_boxOk 8 ⟨5005, 5133, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_147 :
    ltS52_boxOk 8 ⟨5133, 5261, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_148 :
    ltS52_boxOk 8 ⟨5261, 5389, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_149 :
    ltS52_boxOk 8 ⟨5389, 5517, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_150 :
    ltS52_boxOk 8 ⟨5517, 5645, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_151 :
    ltS52_boxOk 8 ⟨5645, 5773, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_152 :
    ltS52_boxOk 8 ⟨5773, 5901, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_153 :
    ltS52_boxOk 8 ⟨5901, 6029, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_154 :
    ltS52_boxOk 8 ⟨6029, 6285, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_155 :
    ltS52_boxOk 8 ⟨6285, 6541, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_156 :
    ltS52_boxOk 8 ⟨6541, 6797, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_157 :
    ltS52_boxOk 8 ⟨6797, 7053, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_158 :
    ltS52_boxOk 8 ⟨7053, 7309, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_159 :
    ltS52_boxOk 8 ⟨7309, 7565, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_160 :
    ltS52_boxOk 8 ⟨7565, 7821, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_161 :
    ltS52_boxOk 8 ⟨7821, 8077, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_162 :
    ltS52_boxOk 8 ⟨8077, 8333, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_163 :
    ltS52_boxOk 8 ⟨8333, 8589, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_164 :
    ltS52_boxOk 8 ⟨8589, 8845, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_165 :
    ltS52_boxOk 8 ⟨8845, 9357, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_166 :
    ltS52_boxOk 8 ⟨9357, 9869, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_167 :
    ltS52_boxOk 8 ⟨9869, 10381, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_168 :
    ltS52_boxOk 8 ⟨10381, 10893, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_169 :
    ltS52_boxOk 8 ⟨10893, 11405, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_170 :
    ltS52_boxOk 8 ⟨11405, 11917, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_171 :
    ltS52_boxOk 8 ⟨11917, 12429, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_172 :
    ltS52_boxOk 8 ⟨12429, 12941, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_173 :
    ltS52_boxOk 8 ⟨12941, 13453, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_174 :
    ltS52_boxOk 8 ⟨13453, 13965, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_175 :
    ltS52_boxOk 8 ⟨13965, 14477, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_176 :
    ltS52_boxOk 8 ⟨14477, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      8 60 1
      2709 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      8 60 1
      9 1 (ltS52_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_59 <|
  hr
private theorem ltS52_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      8 60 1
      3373 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      8 60 1
      2709 256 (ltS52_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_119 <|
  hr
private theorem ltS52_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      8 60 1
      3373 256 ltS52_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp8_176 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS52_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      8 60 1
      9 1 ltS52_sp8_boxes = true :=
  ltS52_sp8_ok_s0 <|
  ltS52_sp8_ok_s1 <|
  ltS52_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
