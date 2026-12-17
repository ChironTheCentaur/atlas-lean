/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS53Core

/-!
# Single Spin Chunk 3 for `[0.5135, 0.5140] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS53` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS53_sp8_0 :
    ltS53_boxOk 8 ⟨2304, 2305, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_1 :
    ltS53_boxOk 8 ⟨2305, 2307, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_2 :
    ltS53_boxOk 8 ⟨2307, 2309, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_3 :
    ltS53_boxOk 8 ⟨2309, 2311, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_4 :
    ltS53_boxOk 8 ⟨2311, 2313, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_5 :
    ltS53_boxOk 8 ⟨2313, 2317, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_6 :
    ltS53_boxOk 8 ⟨2317, 2321, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_7 :
    ltS53_boxOk 8 ⟨2321, 2325, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_8 :
    ltS53_boxOk 8 ⟨2325, 2329, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_9 :
    ltS53_boxOk 8 ⟨2329, 2333, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_10 :
    ltS53_boxOk 8 ⟨2333, 2337, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_11 :
    ltS53_boxOk 8 ⟨2337, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_12 :
    ltS53_boxOk 8 ⟨2341, 2345, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_13 :
    ltS53_boxOk 8 ⟨2345, 2349, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_14 :
    ltS53_boxOk 8 ⟨2349, 2353, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_15 :
    ltS53_boxOk 8 ⟨2353, 2357, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_16 :
    ltS53_boxOk 8 ⟨2357, 2361, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_17 :
    ltS53_boxOk 8 ⟨2361, 2369, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_18 :
    ltS53_boxOk 8 ⟨2369, 2377, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_19 :
    ltS53_boxOk 8 ⟨2377, 2385, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_20 :
    ltS53_boxOk 8 ⟨2385, 2393, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_21 :
    ltS53_boxOk 8 ⟨2393, 2401, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_22 :
    ltS53_boxOk 8 ⟨2401, 2409, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_23 :
    ltS53_boxOk 8 ⟨2409, 2417, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_24 :
    ltS53_boxOk 8 ⟨2417, 2425, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_25 :
    ltS53_boxOk 8 ⟨2425, 2433, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_26 :
    ltS53_boxOk 8 ⟨2433, 2441, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_27 :
    ltS53_boxOk 8 ⟨2441, 2449, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_28 :
    ltS53_boxOk 8 ⟨2449, 2457, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_29 :
    ltS53_boxOk 8 ⟨2457, 2465, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_30 :
    ltS53_boxOk 8 ⟨2465, 2473, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_31 :
    ltS53_boxOk 8 ⟨2473, 2481, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_32 :
    ltS53_boxOk 8 ⟨2481, 2489, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_33 :
    ltS53_boxOk 8 ⟨2489, 2497, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_34 :
    ltS53_boxOk 8 ⟨2497, 2505, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_35 :
    ltS53_boxOk 8 ⟨2505, 2513, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_36 :
    ltS53_boxOk 8 ⟨2513, 2521, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_37 :
    ltS53_boxOk 8 ⟨2521, 2529, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_38 :
    ltS53_boxOk 8 ⟨2529, 2537, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_39 :
    ltS53_boxOk 8 ⟨2537, 2545, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_40 :
    ltS53_boxOk 8 ⟨2545, 2553, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_41 :
    ltS53_boxOk 8 ⟨2553, 2561, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_42 :
    ltS53_boxOk 8 ⟨2561, 2569, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_43 :
    ltS53_boxOk 8 ⟨2569, 2577, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_44 :
    ltS53_boxOk 8 ⟨2577, 2585, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_45 :
    ltS53_boxOk 8 ⟨2585, 2593, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_46 :
    ltS53_boxOk 8 ⟨2593, 2601, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_47 :
    ltS53_boxOk 8 ⟨2601, 2609, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_48 :
    ltS53_boxOk 8 ⟨2609, 2617, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_49 :
    ltS53_boxOk 8 ⟨2617, 2625, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_50 :
    ltS53_boxOk 8 ⟨2625, 2633, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_51 :
    ltS53_boxOk 8 ⟨2633, 2641, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_52 :
    ltS53_boxOk 8 ⟨2641, 2649, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_53 :
    ltS53_boxOk 8 ⟨2649, 2657, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_54 :
    ltS53_boxOk 8 ⟨2657, 2665, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_55 :
    ltS53_boxOk 8 ⟨2665, 2673, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_56 :
    ltS53_boxOk 8 ⟨2673, 2681, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_57 :
    ltS53_boxOk 8 ⟨2681, 2689, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_58 :
    ltS53_boxOk 8 ⟨2689, 2697, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_59 :
    ltS53_boxOk 8 ⟨2697, 2705, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_60 :
    ltS53_boxOk 8 ⟨2705, 2713, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_61 :
    ltS53_boxOk 8 ⟨2713, 2721, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_62 :
    ltS53_boxOk 8 ⟨2721, 2729, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_63 :
    ltS53_boxOk 8 ⟨2729, 2737, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_64 :
    ltS53_boxOk 8 ⟨2737, 2745, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_65 :
    ltS53_boxOk 8 ⟨2745, 2753, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_66 :
    ltS53_boxOk 8 ⟨2753, 2761, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_67 :
    ltS53_boxOk 8 ⟨2761, 2769, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_68 :
    ltS53_boxOk 8 ⟨2769, 2777, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_69 :
    ltS53_boxOk 8 ⟨2777, 2781, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_70 :
    ltS53_boxOk 8 ⟨2781, 2785, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_71 :
    ltS53_boxOk 8 ⟨2785, 2789, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_72 :
    ltS53_boxOk 8 ⟨2789, 2793, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_73 :
    ltS53_boxOk 8 ⟨2793, 2797, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_74 :
    ltS53_boxOk 8 ⟨2797, 2801, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_75 :
    ltS53_boxOk 8 ⟨2801, 2805, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_76 :
    ltS53_boxOk 8 ⟨2805, 2809, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_77 :
    ltS53_boxOk 8 ⟨2809, 2813, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_78 :
    ltS53_boxOk 8 ⟨2813, 2817, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_79 :
    ltS53_boxOk 8 ⟨2817, 2821, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_80 :
    ltS53_boxOk 8 ⟨2821, 2825, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_81 :
    ltS53_boxOk 8 ⟨2825, 2829, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_82 :
    ltS53_boxOk 8 ⟨2829, 2833, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_83 :
    ltS53_boxOk 8 ⟨2833, 2837, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_84 :
    ltS53_boxOk 8 ⟨2837, 2841, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_85 :
    ltS53_boxOk 8 ⟨2841, 2845, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_86 :
    ltS53_boxOk 8 ⟨2845, 2849, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_87 :
    ltS53_boxOk 8 ⟨2849, 2857, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_88 :
    ltS53_boxOk 8 ⟨2857, 2865, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_89 :
    ltS53_boxOk 8 ⟨2865, 2873, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_90 :
    ltS53_boxOk 8 ⟨2873, 2881, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_91 :
    ltS53_boxOk 8 ⟨2881, 2889, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_92 :
    ltS53_boxOk 8 ⟨2889, 2897, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_93 :
    ltS53_boxOk 8 ⟨2897, 2905, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_94 :
    ltS53_boxOk 8 ⟨2905, 2913, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_95 :
    ltS53_boxOk 8 ⟨2913, 2921, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_96 :
    ltS53_boxOk 8 ⟨2921, 2929, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_97 :
    ltS53_boxOk 8 ⟨2929, 2937, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_98 :
    ltS53_boxOk 8 ⟨2937, 2945, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_99 :
    ltS53_boxOk 8 ⟨2945, 2953, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_100 :
    ltS53_boxOk 8 ⟨2953, 2961, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_101 :
    ltS53_boxOk 8 ⟨2961, 2969, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_102 :
    ltS53_boxOk 8 ⟨2969, 2977, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_103 :
    ltS53_boxOk 8 ⟨2977, 2985, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_104 :
    ltS53_boxOk 8 ⟨2985, 2993, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_105 :
    ltS53_boxOk 8 ⟨2993, 3009, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_106 :
    ltS53_boxOk 8 ⟨3009, 3025, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_107 :
    ltS53_boxOk 8 ⟨3025, 3041, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_108 :
    ltS53_boxOk 8 ⟨3041, 3057, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_109 :
    ltS53_boxOk 8 ⟨3057, 3073, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_110 :
    ltS53_boxOk 8 ⟨3073, 3089, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_111 :
    ltS53_boxOk 8 ⟨3089, 3105, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_112 :
    ltS53_boxOk 8 ⟨3105, 3121, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_113 :
    ltS53_boxOk 8 ⟨3121, 3137, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_114 :
    ltS53_boxOk 8 ⟨3137, 3153, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_115 :
    ltS53_boxOk 8 ⟨3153, 3169, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_116 :
    ltS53_boxOk 8 ⟨3169, 3185, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_117 :
    ltS53_boxOk 8 ⟨3185, 3201, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_118 :
    ltS53_boxOk 8 ⟨3201, 3217, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_119 :
    ltS53_boxOk 8 ⟨3217, 3249, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_120 :
    ltS53_boxOk 8 ⟨3249, 3281, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_121 :
    ltS53_boxOk 8 ⟨3281, 3313, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_122 :
    ltS53_boxOk 8 ⟨3313, 3345, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_123 :
    ltS53_boxOk 8 ⟨3345, 3377, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_124 :
    ltS53_boxOk 8 ⟨3377, 3409, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_125 :
    ltS53_boxOk 8 ⟨3409, 3441, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_126 :
    ltS53_boxOk 8 ⟨3441, 3473, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_127 :
    ltS53_boxOk 8 ⟨3473, 3505, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_128 :
    ltS53_boxOk 8 ⟨3505, 3537, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_129 :
    ltS53_boxOk 8 ⟨3537, 3569, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_130 :
    ltS53_boxOk 8 ⟨3569, 3601, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_131 :
    ltS53_boxOk 8 ⟨3601, 3633, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_132 :
    ltS53_boxOk 8 ⟨3633, 3665, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_133 :
    ltS53_boxOk 8 ⟨3665, 3729, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_134 :
    ltS53_boxOk 8 ⟨3729, 3793, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_135 :
    ltS53_boxOk 8 ⟨3793, 3857, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_136 :
    ltS53_boxOk 8 ⟨3857, 3921, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_137 :
    ltS53_boxOk 8 ⟨3921, 3985, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_138 :
    ltS53_boxOk 8 ⟨3985, 4049, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_139 :
    ltS53_boxOk 8 ⟨4049, 4113, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_140 :
    ltS53_boxOk 8 ⟨4113, 4177, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_141 :
    ltS53_boxOk 8 ⟨4177, 4241, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_142 :
    ltS53_boxOk 8 ⟨4241, 4305, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_143 :
    ltS53_boxOk 8 ⟨4305, 4369, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_144 :
    ltS53_boxOk 8 ⟨4369, 4433, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_145 :
    ltS53_boxOk 8 ⟨4433, 4497, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_146 :
    ltS53_boxOk 8 ⟨4497, 4625, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_147 :
    ltS53_boxOk 8 ⟨4625, 4753, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_148 :
    ltS53_boxOk 8 ⟨4753, 4881, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_149 :
    ltS53_boxOk 8 ⟨4881, 5009, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_150 :
    ltS53_boxOk 8 ⟨5009, 5137, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_151 :
    ltS53_boxOk 8 ⟨5137, 5265, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_152 :
    ltS53_boxOk 8 ⟨5265, 5393, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_153 :
    ltS53_boxOk 8 ⟨5393, 5521, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_154 :
    ltS53_boxOk 8 ⟨5521, 5649, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_155 :
    ltS53_boxOk 8 ⟨5649, 5777, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_156 :
    ltS53_boxOk 8 ⟨5777, 5905, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_157 :
    ltS53_boxOk 8 ⟨5905, 6033, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_158 :
    ltS53_boxOk 8 ⟨6033, 6289, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_159 :
    ltS53_boxOk 8 ⟨6289, 6545, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_160 :
    ltS53_boxOk 8 ⟨6545, 6801, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_161 :
    ltS53_boxOk 8 ⟨6801, 7057, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_162 :
    ltS53_boxOk 8 ⟨7057, 7313, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_163 :
    ltS53_boxOk 8 ⟨7313, 7569, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_164 :
    ltS53_boxOk 8 ⟨7569, 7825, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_165 :
    ltS53_boxOk 8 ⟨7825, 8081, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_166 :
    ltS53_boxOk 8 ⟨8081, 8337, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_167 :
    ltS53_boxOk 8 ⟨8337, 8593, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_168 :
    ltS53_boxOk 8 ⟨8593, 8849, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_169 :
    ltS53_boxOk 8 ⟨8849, 9361, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_170 :
    ltS53_boxOk 8 ⟨9361, 9873, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_171 :
    ltS53_boxOk 8 ⟨9873, 10385, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_172 :
    ltS53_boxOk 8 ⟨10385, 10897, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_173 :
    ltS53_boxOk 8 ⟨10897, 11409, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_174 :
    ltS53_boxOk 8 ⟨11409, 11921, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_175 :
    ltS53_boxOk 8 ⟨11921, 12433, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_176 :
    ltS53_boxOk 8 ⟨12433, 12945, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_177 :
    ltS53_boxOk 8 ⟨12945, 13457, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_178 :
    ltS53_boxOk 8 ⟨13457, 13969, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_179 :
    ltS53_boxOk 8 ⟨13969, 14481, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_180 :
    ltS53_boxOk 8 ⟨14481, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp8_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      8 60 1
      2705 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      8 60 1
      9 1 (ltS53_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_59 <|
  hr
private theorem ltS53_sp8_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      8 60 1
      3249 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      8 60 1
      2705 256 (ltS53_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_119 <|
  hr
private theorem ltS53_sp8_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      8 60 1
      14481 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      8 60 1
      3249 256 (ltS53_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_179 <|
  hr
private theorem ltS53_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      8 60 1
      14481 256 ltS53_sp8_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp8_180 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS53_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      8 60 1
      9 1 ltS53_sp8_boxes = true :=
  ltS53_sp8_ok_s0 <|
  ltS53_sp8_ok_s1 <|
  ltS53_sp8_ok_s2 <|
  ltS53_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
