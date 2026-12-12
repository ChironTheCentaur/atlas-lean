/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 7 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..16]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp16_0 :
    ltS20_boxOk 16 ⟨2176, 2177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_1 :
    ltS20_boxOk 16 ⟨2177, 2179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_2 :
    ltS20_boxOk 16 ⟨2179, 2181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_3 :
    ltS20_boxOk 16 ⟨2181, 2183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_4 :
    ltS20_boxOk 16 ⟨2183, 2185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_5 :
    ltS20_boxOk 16 ⟨2185, 2187, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_6 :
    ltS20_boxOk 16 ⟨2187, 2189, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_7 :
    ltS20_boxOk 16 ⟨2189, 2193, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_8 :
    ltS20_boxOk 16 ⟨2193, 2197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_9 :
    ltS20_boxOk 16 ⟨2197, 2201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_10 :
    ltS20_boxOk 16 ⟨2201, 2205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_11 :
    ltS20_boxOk 16 ⟨2205, 2209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_12 :
    ltS20_boxOk 16 ⟨2209, 2213, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_13 :
    ltS20_boxOk 16 ⟨2213, 2217, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_14 :
    ltS20_boxOk 16 ⟨2217, 2221, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_15 :
    ltS20_boxOk 16 ⟨2221, 2225, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_16 :
    ltS20_boxOk 16 ⟨2225, 2229, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_17 :
    ltS20_boxOk 16 ⟨2229, 2233, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_18 :
    ltS20_boxOk 16 ⟨2233, 2237, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_19 :
    ltS20_boxOk 16 ⟨2237, 2241, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_20 :
    ltS20_boxOk 16 ⟨2241, 2245, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_21 :
    ltS20_boxOk 16 ⟨2245, 2249, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_22 :
    ltS20_boxOk 16 ⟨2249, 2253, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_23 :
    ltS20_boxOk 16 ⟨2253, 2257, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_24 :
    ltS20_boxOk 16 ⟨2257, 2261, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_25 :
    ltS20_boxOk 16 ⟨2261, 2265, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_26 :
    ltS20_boxOk 16 ⟨2265, 2269, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_27 :
    ltS20_boxOk 16 ⟨2269, 2273, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_28 :
    ltS20_boxOk 16 ⟨2273, 2277, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_29 :
    ltS20_boxOk 16 ⟨2277, 2281, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_30 :
    ltS20_boxOk 16 ⟨2281, 2285, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_31 :
    ltS20_boxOk 16 ⟨2285, 2289, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_32 :
    ltS20_boxOk 16 ⟨2289, 2297, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_33 :
    ltS20_boxOk 16 ⟨2297, 2305, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_34 :
    ltS20_boxOk 16 ⟨2305, 2313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_35 :
    ltS20_boxOk 16 ⟨2313, 2321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_36 :
    ltS20_boxOk 16 ⟨2321, 2329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_37 :
    ltS20_boxOk 16 ⟨2329, 2337, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_38 :
    ltS20_boxOk 16 ⟨2337, 2345, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_39 :
    ltS20_boxOk 16 ⟨2345, 2353, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_40 :
    ltS20_boxOk 16 ⟨2353, 2361, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_41 :
    ltS20_boxOk 16 ⟨2361, 2369, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_42 :
    ltS20_boxOk 16 ⟨2369, 2377, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_43 :
    ltS20_boxOk 16 ⟨2377, 2385, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_44 :
    ltS20_boxOk 16 ⟨2385, 2393, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_45 :
    ltS20_boxOk 16 ⟨2393, 2401, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_46 :
    ltS20_boxOk 16 ⟨2401, 2409, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_47 :
    ltS20_boxOk 16 ⟨2409, 2417, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_48 :
    ltS20_boxOk 16 ⟨2417, 2425, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_49 :
    ltS20_boxOk 16 ⟨2425, 2433, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_50 :
    ltS20_boxOk 16 ⟨2433, 2441, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_51 :
    ltS20_boxOk 16 ⟨2441, 2449, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_52 :
    ltS20_boxOk 16 ⟨2449, 2457, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_53 :
    ltS20_boxOk 16 ⟨2457, 2465, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_54 :
    ltS20_boxOk 16 ⟨2465, 2473, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_55 :
    ltS20_boxOk 16 ⟨2473, 2481, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_56 :
    ltS20_boxOk 16 ⟨2481, 2489, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_57 :
    ltS20_boxOk 16 ⟨2489, 2497, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_58 :
    ltS20_boxOk 16 ⟨2497, 2505, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_59 :
    ltS20_boxOk 16 ⟨2505, 2513, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_60 :
    ltS20_boxOk 16 ⟨2513, 2521, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_61 :
    ltS20_boxOk 16 ⟨2521, 2529, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_62 :
    ltS20_boxOk 16 ⟨2529, 2537, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_63 :
    ltS20_boxOk 16 ⟨2537, 2545, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_64 :
    ltS20_boxOk 16 ⟨2545, 2553, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_65 :
    ltS20_boxOk 16 ⟨2553, 2561, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_66 :
    ltS20_boxOk 16 ⟨2561, 2569, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_67 :
    ltS20_boxOk 16 ⟨2569, 2577, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_68 :
    ltS20_boxOk 16 ⟨2577, 2585, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_69 :
    ltS20_boxOk 16 ⟨2585, 2593, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_70 :
    ltS20_boxOk 16 ⟨2593, 2609, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_71 :
    ltS20_boxOk 16 ⟨2609, 2625, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_72 :
    ltS20_boxOk 16 ⟨2625, 2641, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_73 :
    ltS20_boxOk 16 ⟨2641, 2657, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_74 :
    ltS20_boxOk 16 ⟨2657, 2673, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_75 :
    ltS20_boxOk 16 ⟨2673, 2689, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_76 :
    ltS20_boxOk 16 ⟨2689, 2705, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_77 :
    ltS20_boxOk 16 ⟨2705, 2721, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_78 :
    ltS20_boxOk 16 ⟨2721, 2737, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_79 :
    ltS20_boxOk 16 ⟨2737, 2753, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_80 :
    ltS20_boxOk 16 ⟨2753, 2769, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_81 :
    ltS20_boxOk 16 ⟨2769, 2785, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_82 :
    ltS20_boxOk 16 ⟨2785, 2801, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_83 :
    ltS20_boxOk 16 ⟨2801, 2817, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_84 :
    ltS20_boxOk 16 ⟨2817, 2833, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_85 :
    ltS20_boxOk 16 ⟨2833, 2849, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_86 :
    ltS20_boxOk 16 ⟨2849, 2865, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_87 :
    ltS20_boxOk 16 ⟨2865, 2881, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_88 :
    ltS20_boxOk 16 ⟨2881, 2897, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_89 :
    ltS20_boxOk 16 ⟨2897, 2913, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_90 :
    ltS20_boxOk 16 ⟨2913, 2929, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_91 :
    ltS20_boxOk 16 ⟨2929, 2945, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_92 :
    ltS20_boxOk 16 ⟨2945, 2961, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_93 :
    ltS20_boxOk 16 ⟨2961, 2977, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_94 :
    ltS20_boxOk 16 ⟨2977, 2993, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_95 :
    ltS20_boxOk 16 ⟨2993, 3009, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_96 :
    ltS20_boxOk 16 ⟨3009, 3025, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_97 :
    ltS20_boxOk 16 ⟨3025, 3041, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_98 :
    ltS20_boxOk 16 ⟨3041, 3073, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_99 :
    ltS20_boxOk 16 ⟨3073, 3105, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_100 :
    ltS20_boxOk 16 ⟨3105, 3137, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_101 :
    ltS20_boxOk 16 ⟨3137, 3169, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_102 :
    ltS20_boxOk 16 ⟨3169, 3201, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_103 :
    ltS20_boxOk 16 ⟨3201, 3233, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_104 :
    ltS20_boxOk 16 ⟨3233, 3265, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_105 :
    ltS20_boxOk 16 ⟨3265, 3297, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_106 :
    ltS20_boxOk 16 ⟨3297, 3329, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_107 :
    ltS20_boxOk 16 ⟨3329, 3361, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_108 :
    ltS20_boxOk 16 ⟨3361, 3393, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_109 :
    ltS20_boxOk 16 ⟨3393, 3425, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_110 :
    ltS20_boxOk 16 ⟨3425, 3457, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_111 :
    ltS20_boxOk 16 ⟨3457, 3489, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_112 :
    ltS20_boxOk 16 ⟨3489, 3521, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_113 :
    ltS20_boxOk 16 ⟨3521, 3553, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_114 :
    ltS20_boxOk 16 ⟨3553, 3585, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_115 :
    ltS20_boxOk 16 ⟨3585, 3617, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_116 :
    ltS20_boxOk 16 ⟨3617, 3649, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_117 :
    ltS20_boxOk 16 ⟨3649, 3681, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_118 :
    ltS20_boxOk 16 ⟨3681, 3713, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_119 :
    ltS20_boxOk 16 ⟨3713, 3745, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_120 :
    ltS20_boxOk 16 ⟨3745, 3777, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_121 :
    ltS20_boxOk 16 ⟨3777, 3841, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_122 :
    ltS20_boxOk 16 ⟨3841, 3905, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_123 :
    ltS20_boxOk 16 ⟨3905, 3969, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_124 :
    ltS20_boxOk 16 ⟨3969, 4033, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_125 :
    ltS20_boxOk 16 ⟨4033, 4097, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_126 :
    ltS20_boxOk 16 ⟨4097, 4161, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_127 :
    ltS20_boxOk 16 ⟨4161, 4225, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_128 :
    ltS20_boxOk 16 ⟨4225, 4289, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_129 :
    ltS20_boxOk 16 ⟨4289, 4353, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_130 :
    ltS20_boxOk 16 ⟨4353, 4417, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_131 :
    ltS20_boxOk 16 ⟨4417, 4481, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_132 :
    ltS20_boxOk 16 ⟨4481, 4545, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_133 :
    ltS20_boxOk 16 ⟨4545, 4609, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_134 :
    ltS20_boxOk 16 ⟨4609, 4673, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_135 :
    ltS20_boxOk 16 ⟨4673, 4737, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_136 :
    ltS20_boxOk 16 ⟨4737, 4801, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_137 :
    ltS20_boxOk 16 ⟨4801, 4865, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_138 :
    ltS20_boxOk 16 ⟨4865, 4929, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_139 :
    ltS20_boxOk 16 ⟨4929, 4993, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_140 :
    ltS20_boxOk 16 ⟨4993, 5057, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_141 :
    ltS20_boxOk 16 ⟨5057, 5185, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_142 :
    ltS20_boxOk 16 ⟨5185, 5313, 128, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_143 :
    ltS20_boxOk 16 ⟨5313, 5441, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_144 :
    ltS20_boxOk 16 ⟨5441, 5569, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_145 :
    ltS20_boxOk 16 ⟨5569, 5697, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_146 :
    ltS20_boxOk 16 ⟨5697, 5825, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_147 :
    ltS20_boxOk 16 ⟨5825, 5953, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_148 :
    ltS20_boxOk 16 ⟨5953, 6081, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_149 :
    ltS20_boxOk 16 ⟨6081, 6209, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_150 :
    ltS20_boxOk 16 ⟨6209, 6337, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_151 :
    ltS20_boxOk 16 ⟨6337, 6465, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_152 :
    ltS20_boxOk 16 ⟨6465, 6593, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_153 :
    ltS20_boxOk 16 ⟨6593, 6721, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_154 :
    ltS20_boxOk 16 ⟨6721, 6849, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_155 :
    ltS20_boxOk 16 ⟨6849, 6977, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_156 :
    ltS20_boxOk 16 ⟨6977, 7168, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp16_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      16 56 1
      2513 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      16 56 1
      17 1 (ltS20_sp16_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_59 <|
  hr
private theorem ltS20_sp16_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      16 56 1
      3745 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      16 56 1
      2513 128 (ltS20_sp16_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_119 <|
  hr
private theorem ltS20_sp16_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      16 56 1
      3745 128 ltS20_sp16_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp16_156 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      16 56 1
      17 1 ltS20_sp16_boxes = true :=
  ltS20_sp16_ok_s0 <|
  ltS20_sp16_ok_s1 <|
  ltS20_sp16_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
