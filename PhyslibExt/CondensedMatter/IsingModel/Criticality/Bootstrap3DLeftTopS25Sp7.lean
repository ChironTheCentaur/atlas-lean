/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Core

/-!
# Single Spin Chunk 7 for `[0.5051, 0.505325] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..16]` for `ltS25` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS25_sp16_0 :
    ltS25_boxOk 16 ⟨2176, 2177, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_1 :
    ltS25_boxOk 16 ⟨2177, 2179, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_2 :
    ltS25_boxOk 16 ⟨2179, 2181, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_3 :
    ltS25_boxOk 16 ⟨2181, 2183, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_4 :
    ltS25_boxOk 16 ⟨2183, 2185, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_5 :
    ltS25_boxOk 16 ⟨2185, 2187, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_6 :
    ltS25_boxOk 16 ⟨2187, 2189, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_7 :
    ltS25_boxOk 16 ⟨2189, 2191, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_8 :
    ltS25_boxOk 16 ⟨2191, 2195, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_9 :
    ltS25_boxOk 16 ⟨2195, 2199, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_10 :
    ltS25_boxOk 16 ⟨2199, 2203, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_11 :
    ltS25_boxOk 16 ⟨2203, 2207, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_12 :
    ltS25_boxOk 16 ⟨2207, 2211, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_13 :
    ltS25_boxOk 16 ⟨2211, 2215, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_14 :
    ltS25_boxOk 16 ⟨2215, 2219, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_15 :
    ltS25_boxOk 16 ⟨2219, 2223, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_16 :
    ltS25_boxOk 16 ⟨2223, 2227, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_17 :
    ltS25_boxOk 16 ⟨2227, 2231, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_18 :
    ltS25_boxOk 16 ⟨2231, 2235, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_19 :
    ltS25_boxOk 16 ⟨2235, 2239, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_20 :
    ltS25_boxOk 16 ⟨2239, 2243, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_21 :
    ltS25_boxOk 16 ⟨2243, 2247, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_22 :
    ltS25_boxOk 16 ⟨2247, 2251, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_23 :
    ltS25_boxOk 16 ⟨2251, 2255, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_24 :
    ltS25_boxOk 16 ⟨2255, 2259, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_25 :
    ltS25_boxOk 16 ⟨2259, 2263, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_26 :
    ltS25_boxOk 16 ⟨2263, 2267, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_27 :
    ltS25_boxOk 16 ⟨2267, 2271, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_28 :
    ltS25_boxOk 16 ⟨2271, 2275, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_29 :
    ltS25_boxOk 16 ⟨2275, 2279, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_30 :
    ltS25_boxOk 16 ⟨2279, 2283, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_31 :
    ltS25_boxOk 16 ⟨2283, 2287, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_32 :
    ltS25_boxOk 16 ⟨2287, 2291, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_33 :
    ltS25_boxOk 16 ⟨2291, 2299, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_34 :
    ltS25_boxOk 16 ⟨2299, 2307, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_35 :
    ltS25_boxOk 16 ⟨2307, 2315, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_36 :
    ltS25_boxOk 16 ⟨2315, 2323, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_37 :
    ltS25_boxOk 16 ⟨2323, 2331, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_38 :
    ltS25_boxOk 16 ⟨2331, 2339, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_39 :
    ltS25_boxOk 16 ⟨2339, 2347, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_40 :
    ltS25_boxOk 16 ⟨2347, 2355, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_41 :
    ltS25_boxOk 16 ⟨2355, 2363, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_42 :
    ltS25_boxOk 16 ⟨2363, 2371, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_43 :
    ltS25_boxOk 16 ⟨2371, 2379, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_44 :
    ltS25_boxOk 16 ⟨2379, 2387, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_45 :
    ltS25_boxOk 16 ⟨2387, 2395, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_46 :
    ltS25_boxOk 16 ⟨2395, 2403, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_47 :
    ltS25_boxOk 16 ⟨2403, 2411, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_48 :
    ltS25_boxOk 16 ⟨2411, 2419, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_49 :
    ltS25_boxOk 16 ⟨2419, 2427, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_50 :
    ltS25_boxOk 16 ⟨2427, 2435, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_51 :
    ltS25_boxOk 16 ⟨2435, 2443, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_52 :
    ltS25_boxOk 16 ⟨2443, 2451, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_53 :
    ltS25_boxOk 16 ⟨2451, 2459, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_54 :
    ltS25_boxOk 16 ⟨2459, 2467, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_55 :
    ltS25_boxOk 16 ⟨2467, 2475, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_56 :
    ltS25_boxOk 16 ⟨2475, 2483, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_57 :
    ltS25_boxOk 16 ⟨2483, 2491, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_58 :
    ltS25_boxOk 16 ⟨2491, 2499, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_59 :
    ltS25_boxOk 16 ⟨2499, 2507, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_60 :
    ltS25_boxOk 16 ⟨2507, 2515, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_61 :
    ltS25_boxOk 16 ⟨2515, 2523, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_62 :
    ltS25_boxOk 16 ⟨2523, 2531, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_63 :
    ltS25_boxOk 16 ⟨2531, 2539, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_64 :
    ltS25_boxOk 16 ⟨2539, 2547, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_65 :
    ltS25_boxOk 16 ⟨2547, 2555, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_66 :
    ltS25_boxOk 16 ⟨2555, 2563, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_67 :
    ltS25_boxOk 16 ⟨2563, 2571, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_68 :
    ltS25_boxOk 16 ⟨2571, 2579, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_69 :
    ltS25_boxOk 16 ⟨2579, 2587, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_70 :
    ltS25_boxOk 16 ⟨2587, 2595, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_71 :
    ltS25_boxOk 16 ⟨2595, 2611, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_72 :
    ltS25_boxOk 16 ⟨2611, 2627, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_73 :
    ltS25_boxOk 16 ⟨2627, 2643, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_74 :
    ltS25_boxOk 16 ⟨2643, 2659, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_75 :
    ltS25_boxOk 16 ⟨2659, 2675, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_76 :
    ltS25_boxOk 16 ⟨2675, 2691, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_77 :
    ltS25_boxOk 16 ⟨2691, 2707, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_78 :
    ltS25_boxOk 16 ⟨2707, 2723, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_79 :
    ltS25_boxOk 16 ⟨2723, 2739, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_80 :
    ltS25_boxOk 16 ⟨2739, 2755, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_81 :
    ltS25_boxOk 16 ⟨2755, 2771, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_82 :
    ltS25_boxOk 16 ⟨2771, 2787, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_83 :
    ltS25_boxOk 16 ⟨2787, 2803, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_84 :
    ltS25_boxOk 16 ⟨2803, 2819, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_85 :
    ltS25_boxOk 16 ⟨2819, 2835, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_86 :
    ltS25_boxOk 16 ⟨2835, 2851, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_87 :
    ltS25_boxOk 16 ⟨2851, 2867, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_88 :
    ltS25_boxOk 16 ⟨2867, 2883, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_89 :
    ltS25_boxOk 16 ⟨2883, 2899, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_90 :
    ltS25_boxOk 16 ⟨2899, 2915, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_91 :
    ltS25_boxOk 16 ⟨2915, 2931, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_92 :
    ltS25_boxOk 16 ⟨2931, 2947, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_93 :
    ltS25_boxOk 16 ⟨2947, 2963, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_94 :
    ltS25_boxOk 16 ⟨2963, 2979, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_95 :
    ltS25_boxOk 16 ⟨2979, 2995, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_96 :
    ltS25_boxOk 16 ⟨2995, 3011, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_97 :
    ltS25_boxOk 16 ⟨3011, 3027, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_98 :
    ltS25_boxOk 16 ⟨3027, 3043, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_99 :
    ltS25_boxOk 16 ⟨3043, 3075, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_100 :
    ltS25_boxOk 16 ⟨3075, 3107, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_101 :
    ltS25_boxOk 16 ⟨3107, 3139, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_102 :
    ltS25_boxOk 16 ⟨3139, 3171, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_103 :
    ltS25_boxOk 16 ⟨3171, 3203, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_104 :
    ltS25_boxOk 16 ⟨3203, 3235, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_105 :
    ltS25_boxOk 16 ⟨3235, 3267, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_106 :
    ltS25_boxOk 16 ⟨3267, 3299, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_107 :
    ltS25_boxOk 16 ⟨3299, 3331, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_108 :
    ltS25_boxOk 16 ⟨3331, 3363, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_109 :
    ltS25_boxOk 16 ⟨3363, 3395, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_110 :
    ltS25_boxOk 16 ⟨3395, 3427, 128, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_111 :
    ltS25_boxOk 16 ⟨3427, 3459, 128, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_112 :
    ltS25_boxOk 16 ⟨3459, 3491, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_113 :
    ltS25_boxOk 16 ⟨3491, 3523, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_114 :
    ltS25_boxOk 16 ⟨3523, 3555, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_115 :
    ltS25_boxOk 16 ⟨3555, 3587, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_116 :
    ltS25_boxOk 16 ⟨3587, 3619, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_117 :
    ltS25_boxOk 16 ⟨3619, 3651, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_118 :
    ltS25_boxOk 16 ⟨3651, 3683, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_119 :
    ltS25_boxOk 16 ⟨3683, 3715, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_120 :
    ltS25_boxOk 16 ⟨3715, 3747, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_121 :
    ltS25_boxOk 16 ⟨3747, 3779, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_122 :
    ltS25_boxOk 16 ⟨3779, 3843, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_123 :
    ltS25_boxOk 16 ⟨3843, 3907, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_124 :
    ltS25_boxOk 16 ⟨3907, 3971, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_125 :
    ltS25_boxOk 16 ⟨3971, 4035, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_126 :
    ltS25_boxOk 16 ⟨4035, 4099, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_127 :
    ltS25_boxOk 16 ⟨4099, 4163, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_128 :
    ltS25_boxOk 16 ⟨4163, 4227, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_129 :
    ltS25_boxOk 16 ⟨4227, 4291, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_130 :
    ltS25_boxOk 16 ⟨4291, 4355, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_131 :
    ltS25_boxOk 16 ⟨4355, 4419, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_132 :
    ltS25_boxOk 16 ⟨4419, 4483, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_133 :
    ltS25_boxOk 16 ⟨4483, 4547, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_134 :
    ltS25_boxOk 16 ⟨4547, 4611, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_135 :
    ltS25_boxOk 16 ⟨4611, 4675, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_136 :
    ltS25_boxOk 16 ⟨4675, 4739, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_137 :
    ltS25_boxOk 16 ⟨4739, 4803, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_138 :
    ltS25_boxOk 16 ⟨4803, 4867, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_139 :
    ltS25_boxOk 16 ⟨4867, 4931, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_140 :
    ltS25_boxOk 16 ⟨4931, 4995, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_141 :
    ltS25_boxOk 16 ⟨4995, 5059, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_142 :
    ltS25_boxOk 16 ⟨5059, 5187, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_143 :
    ltS25_boxOk 16 ⟨5187, 5315, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_144 :
    ltS25_boxOk 16 ⟨5315, 5443, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_145 :
    ltS25_boxOk 16 ⟨5443, 5571, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_146 :
    ltS25_boxOk 16 ⟨5571, 5699, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_147 :
    ltS25_boxOk 16 ⟨5699, 5827, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_148 :
    ltS25_boxOk 16 ⟨5827, 5955, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_149 :
    ltS25_boxOk 16 ⟨5955, 6083, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_150 :
    ltS25_boxOk 16 ⟨6083, 6211, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_151 :
    ltS25_boxOk 16 ⟨6211, 6339, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_152 :
    ltS25_boxOk 16 ⟨6339, 6467, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_153 :
    ltS25_boxOk 16 ⟨6467, 6595, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_154 :
    ltS25_boxOk 16 ⟨6595, 6723, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_155 :
    ltS25_boxOk 16 ⟨6723, 6851, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_156 :
    ltS25_boxOk 16 ⟨6851, 6979, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_157 :
    ltS25_boxOk 16 ⟨6979, 7107, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_158 :
    ltS25_boxOk 16 ⟨7107, 7235, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_159 :
    ltS25_boxOk 16 ⟨7235, 7363, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_160 :
    ltS25_boxOk 16 ⟨7363, 7491, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_161 :
    ltS25_boxOk 16 ⟨7491, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp16_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      16 60 1
      2507 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      16 60 1
      17 1 (ltS25_sp16_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_59 <|
  hr
private theorem ltS25_sp16_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      16 60 1
      3715 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      16 60 1
      2507 128 (ltS25_sp16_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_119 <|
  hr
private theorem ltS25_sp16_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      16 60 1
      3715 128 ltS25_sp16_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp16_161 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS25_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      16 60 1
      17 1 ltS25_sp16_boxes = true :=
  ltS25_sp16_ok_s0 <|
  ltS25_sp16_ok_s1 <|
  ltS25_sp16_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
