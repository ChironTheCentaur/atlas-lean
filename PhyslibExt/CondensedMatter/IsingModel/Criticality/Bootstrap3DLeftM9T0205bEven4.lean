/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0205bCore

/-!
# Mixed Even Chunk 4 for `[0.5165,0.517]x[1.3865,1.387]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9t02_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_05b_ev8_0 :
    m9t02_05b_evBoxOk 8 ⟨2304, 2305, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_1 :
    m9t02_05b_evBoxOk 8 ⟨2305, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_2 :
    m9t02_05b_evBoxOk 8 ⟨2307, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_3 :
    m9t02_05b_evBoxOk 8 ⟨2309, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_4 :
    m9t02_05b_evBoxOk 8 ⟨2311, 2315, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_5 :
    m9t02_05b_evBoxOk 8 ⟨2315, 2319, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_6 :
    m9t02_05b_evBoxOk 8 ⟨2319, 2323, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_7 :
    m9t02_05b_evBoxOk 8 ⟨2323, 2327, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_8 :
    m9t02_05b_evBoxOk 8 ⟨2327, 2331, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_9 :
    m9t02_05b_evBoxOk 8 ⟨2331, 2335, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_10 :
    m9t02_05b_evBoxOk 8 ⟨2335, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_11 :
    m9t02_05b_evBoxOk 8 ⟨2339, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_12 :
    m9t02_05b_evBoxOk 8 ⟨2343, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_13 :
    m9t02_05b_evBoxOk 8 ⟨2347, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_14 :
    m9t02_05b_evBoxOk 8 ⟨2351, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_15 :
    m9t02_05b_evBoxOk 8 ⟨2355, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_16 :
    m9t02_05b_evBoxOk 8 ⟨2359, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_17 :
    m9t02_05b_evBoxOk 8 ⟨2363, 2371, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_18 :
    m9t02_05b_evBoxOk 8 ⟨2371, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_19 :
    m9t02_05b_evBoxOk 8 ⟨2379, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_20 :
    m9t02_05b_evBoxOk 8 ⟨2387, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_21 :
    m9t02_05b_evBoxOk 8 ⟨2395, 2403, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_22 :
    m9t02_05b_evBoxOk 8 ⟨2403, 2411, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_23 :
    m9t02_05b_evBoxOk 8 ⟨2411, 2419, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_24 :
    m9t02_05b_evBoxOk 8 ⟨2419, 2427, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_25 :
    m9t02_05b_evBoxOk 8 ⟨2427, 2435, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_26 :
    m9t02_05b_evBoxOk 8 ⟨2435, 2443, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_27 :
    m9t02_05b_evBoxOk 8 ⟨2443, 2451, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_28 :
    m9t02_05b_evBoxOk 8 ⟨2451, 2459, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_29 :
    m9t02_05b_evBoxOk 8 ⟨2459, 2467, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_30 :
    m9t02_05b_evBoxOk 8 ⟨2467, 2475, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_31 :
    m9t02_05b_evBoxOk 8 ⟨2475, 2483, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_32 :
    m9t02_05b_evBoxOk 8 ⟨2483, 2491, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_33 :
    m9t02_05b_evBoxOk 8 ⟨2491, 2499, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_34 :
    m9t02_05b_evBoxOk 8 ⟨2499, 2507, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_35 :
    m9t02_05b_evBoxOk 8 ⟨2507, 2523, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_36 :
    m9t02_05b_evBoxOk 8 ⟨2523, 2531, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_37 :
    m9t02_05b_evBoxOk 8 ⟨2531, 2539, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_38 :
    m9t02_05b_evBoxOk 8 ⟨2539, 2547, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_39 :
    m9t02_05b_evBoxOk 8 ⟨2547, 2555, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_40 :
    m9t02_05b_evBoxOk 8 ⟨2555, 2563, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_41 :
    m9t02_05b_evBoxOk 8 ⟨2563, 2571, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_42 :
    m9t02_05b_evBoxOk 8 ⟨2571, 2579, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_43 :
    m9t02_05b_evBoxOk 8 ⟨2579, 2587, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_44 :
    m9t02_05b_evBoxOk 8 ⟨2587, 2595, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_45 :
    m9t02_05b_evBoxOk 8 ⟨2595, 2603, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_46 :
    m9t02_05b_evBoxOk 8 ⟨2603, 2611, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_47 :
    m9t02_05b_evBoxOk 8 ⟨2611, 2619, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_48 :
    m9t02_05b_evBoxOk 8 ⟨2619, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_49 :
    m9t02_05b_evBoxOk 8 ⟨2627, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_50 :
    m9t02_05b_evBoxOk 8 ⟨2635, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_51 :
    m9t02_05b_evBoxOk 8 ⟨2643, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_52 :
    m9t02_05b_evBoxOk 8 ⟨2651, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_53 :
    m9t02_05b_evBoxOk 8 ⟨2659, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_54 :
    m9t02_05b_evBoxOk 8 ⟨2667, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_55 :
    m9t02_05b_evBoxOk 8 ⟨2675, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_56 :
    m9t02_05b_evBoxOk 8 ⟨2683, 2691, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_57 :
    m9t02_05b_evBoxOk 8 ⟨2691, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_58 :
    m9t02_05b_evBoxOk 8 ⟨2695, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_59 :
    m9t02_05b_evBoxOk 8 ⟨2699, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_60 :
    m9t02_05b_evBoxOk 8 ⟨2703, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_61 :
    m9t02_05b_evBoxOk 8 ⟨2707, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_62 :
    m9t02_05b_evBoxOk 8 ⟨2711, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_63 :
    m9t02_05b_evBoxOk 8 ⟨2715, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_64 :
    m9t02_05b_evBoxOk 8 ⟨2719, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_65 :
    m9t02_05b_evBoxOk 8 ⟨2723, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_66 :
    m9t02_05b_evBoxOk 8 ⟨2727, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_67 :
    m9t02_05b_evBoxOk 8 ⟨2731, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_68 :
    m9t02_05b_evBoxOk 8 ⟨2735, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_69 :
    m9t02_05b_evBoxOk 8 ⟨2739, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_70 :
    m9t02_05b_evBoxOk 8 ⟨2743, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_71 :
    m9t02_05b_evBoxOk 8 ⟨2747, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_72 :
    m9t02_05b_evBoxOk 8 ⟨2751, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_73 :
    m9t02_05b_evBoxOk 8 ⟨2755, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_74 :
    m9t02_05b_evBoxOk 8 ⟨2759, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_75 :
    m9t02_05b_evBoxOk 8 ⟨2763, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_76 :
    m9t02_05b_evBoxOk 8 ⟨2767, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_77 :
    m9t02_05b_evBoxOk 8 ⟨2771, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_78 :
    m9t02_05b_evBoxOk 8 ⟨2775, 2783, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_79 :
    m9t02_05b_evBoxOk 8 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_80 :
    m9t02_05b_evBoxOk 8 ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_81 :
    m9t02_05b_evBoxOk 8 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_82 :
    m9t02_05b_evBoxOk 8 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_83 :
    m9t02_05b_evBoxOk 8 ⟨2815, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_84 :
    m9t02_05b_evBoxOk 8 ⟨2823, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_85 :
    m9t02_05b_evBoxOk 8 ⟨2831, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_86 :
    m9t02_05b_evBoxOk 8 ⟨2839, 2847, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_87 :
    m9t02_05b_evBoxOk 8 ⟨2847, 2855, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_88 :
    m9t02_05b_evBoxOk 8 ⟨2855, 2863, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_89 :
    m9t02_05b_evBoxOk 8 ⟨2863, 2871, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_90 :
    m9t02_05b_evBoxOk 8 ⟨2871, 2879, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_91 :
    m9t02_05b_evBoxOk 8 ⟨2879, 2895, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_92 :
    m9t02_05b_evBoxOk 8 ⟨2895, 2911, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_93 :
    m9t02_05b_evBoxOk 8 ⟨2911, 2927, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_94 :
    m9t02_05b_evBoxOk 8 ⟨2927, 2943, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_95 :
    m9t02_05b_evBoxOk 8 ⟨2943, 2959, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_96 :
    m9t02_05b_evBoxOk 8 ⟨2959, 2975, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_97 :
    m9t02_05b_evBoxOk 8 ⟨2975, 2991, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_98 :
    m9t02_05b_evBoxOk 8 ⟨2991, 3007, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_99 :
    m9t02_05b_evBoxOk 8 ⟨3007, 3023, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_100 :
    m9t02_05b_evBoxOk 8 ⟨3023, 3039, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_101 :
    m9t02_05b_evBoxOk 8 ⟨3039, 3055, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_102 :
    m9t02_05b_evBoxOk 8 ⟨3055, 3071, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_103 :
    m9t02_05b_evBoxOk 8 ⟨3071, 3087, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_104 :
    m9t02_05b_evBoxOk 8 ⟨3087, 3103, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_105 :
    m9t02_05b_evBoxOk 8 ⟨3103, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_106 :
    m9t02_05b_evBoxOk 8 ⟨3119, 3135, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_107 :
    m9t02_05b_evBoxOk 8 ⟨3135, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_108 :
    m9t02_05b_evBoxOk 8 ⟨3151, 3167, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_109 :
    m9t02_05b_evBoxOk 8 ⟨3167, 3183, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_110 :
    m9t02_05b_evBoxOk 8 ⟨3183, 3215, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_111 :
    m9t02_05b_evBoxOk 8 ⟨3215, 3247, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_112 :
    m9t02_05b_evBoxOk 8 ⟨3247, 3279, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_113 :
    m9t02_05b_evBoxOk 8 ⟨3279, 3311, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_114 :
    m9t02_05b_evBoxOk 8 ⟨3311, 3343, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_115 :
    m9t02_05b_evBoxOk 8 ⟨3343, 3375, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_116 :
    m9t02_05b_evBoxOk 8 ⟨3375, 3407, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_117 :
    m9t02_05b_evBoxOk 8 ⟨3407, 3439, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_118 :
    m9t02_05b_evBoxOk 8 ⟨3439, 3471, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_119 :
    m9t02_05b_evBoxOk 8 ⟨3471, 3503, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_120 :
    m9t02_05b_evBoxOk 8 ⟨3503, 3535, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_121 :
    m9t02_05b_evBoxOk 8 ⟨3535, 3567, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_122 :
    m9t02_05b_evBoxOk 8 ⟨3567, 3599, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_123 :
    m9t02_05b_evBoxOk 8 ⟨3599, 3631, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_124 :
    m9t02_05b_evBoxOk 8 ⟨3631, 3663, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_125 :
    m9t02_05b_evBoxOk 8 ⟨3663, 3695, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_126 :
    m9t02_05b_evBoxOk 8 ⟨3695, 3727, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_127 :
    m9t02_05b_evBoxOk 8 ⟨3727, 3759, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_128 :
    m9t02_05b_evBoxOk 8 ⟨3759, 3791, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_129 :
    m9t02_05b_evBoxOk 8 ⟨3791, 3823, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_130 :
    m9t02_05b_evBoxOk 8 ⟨3823, 3855, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_131 :
    m9t02_05b_evBoxOk 8 ⟨3855, 3887, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_132 :
    m9t02_05b_evBoxOk 8 ⟨3887, 3919, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_133 :
    m9t02_05b_evBoxOk 8 ⟨3919, 3951, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_134 :
    m9t02_05b_evBoxOk 8 ⟨3951, 3983, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_135 :
    m9t02_05b_evBoxOk 8 ⟨3983, 4015, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_136 :
    m9t02_05b_evBoxOk 8 ⟨4015, 4047, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_137 :
    m9t02_05b_evBoxOk 8 ⟨4047, 4079, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_138 :
    m9t02_05b_evBoxOk 8 ⟨4079, 4143, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_139 :
    m9t02_05b_evBoxOk 8 ⟨4143, 4207, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_140 :
    m9t02_05b_evBoxOk 8 ⟨4207, 4271, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_141 :
    m9t02_05b_evBoxOk 8 ⟨4271, 4335, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_142 :
    m9t02_05b_evBoxOk 8 ⟨4335, 4399, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_143 :
    m9t02_05b_evBoxOk 8 ⟨4399, 4463, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_144 :
    m9t02_05b_evBoxOk 8 ⟨4463, 4527, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_145 :
    m9t02_05b_evBoxOk 8 ⟨4527, 4591, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_146 :
    m9t02_05b_evBoxOk 8 ⟨4591, 4655, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_147 :
    m9t02_05b_evBoxOk 8 ⟨4655, 4719, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_148 :
    m9t02_05b_evBoxOk 8 ⟨4719, 4783, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_149 :
    m9t02_05b_evBoxOk 8 ⟨4783, 4847, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_150 :
    m9t02_05b_evBoxOk 8 ⟨4847, 4911, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_151 :
    m9t02_05b_evBoxOk 8 ⟨4911, 4975, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_152 :
    m9t02_05b_evBoxOk 8 ⟨4975, 5039, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_153 :
    m9t02_05b_evBoxOk 8 ⟨5039, 5103, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_154 :
    m9t02_05b_evBoxOk 8 ⟨5103, 5167, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_155 :
    m9t02_05b_evBoxOk 8 ⟨5167, 5231, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_156 :
    m9t02_05b_evBoxOk 8 ⟨5231, 5295, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_157 :
    m9t02_05b_evBoxOk 8 ⟨5295, 5359, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_158 :
    m9t02_05b_evBoxOk 8 ⟨5359, 5423, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_159 :
    m9t02_05b_evBoxOk 8 ⟨5423, 5487, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_160 :
    m9t02_05b_evBoxOk 8 ⟨5487, 5551, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_161 :
    m9t02_05b_evBoxOk 8 ⟨5551, 5615, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_162 :
    m9t02_05b_evBoxOk 8 ⟨5615, 5743, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_163 :
    m9t02_05b_evBoxOk 8 ⟨5743, 5871, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_164 :
    m9t02_05b_evBoxOk 8 ⟨5871, 5999, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_165 :
    m9t02_05b_evBoxOk 8 ⟨5999, 6127, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_166 :
    m9t02_05b_evBoxOk 8 ⟨6127, 6255, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_167 :
    m9t02_05b_evBoxOk 8 ⟨6255, 6383, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_168 :
    m9t02_05b_evBoxOk 8 ⟨6383, 6511, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_169 :
    m9t02_05b_evBoxOk 8 ⟨6511, 6639, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_170 :
    m9t02_05b_evBoxOk 8 ⟨6639, 6767, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_171 :
    m9t02_05b_evBoxOk 8 ⟨6767, 6895, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_172 :
    m9t02_05b_evBoxOk 8 ⟨6895, 7023, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_173 :
    m9t02_05b_evBoxOk 8 ⟨7023, 7151, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_174 :
    m9t02_05b_evBoxOk 8 ⟨7151, 7279, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_175 :
    m9t02_05b_evBoxOk 8 ⟨7279, 7407, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_176 :
    m9t02_05b_evBoxOk 8 ⟨7407, 7535, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_177 :
    m9t02_05b_evBoxOk 8 ⟨7535, 7663, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_178 :
    m9t02_05b_evBoxOk 8 ⟨7663, 7791, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_179 :
    m9t02_05b_evBoxOk 8 ⟨7791, 7919, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_180 :
    m9t02_05b_evBoxOk 8 ⟨7919, 8047, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_181 :
    m9t02_05b_evBoxOk 8 ⟨8047, 8303, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_182 :
    m9t02_05b_evBoxOk 8 ⟨8303, 8559, 256, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_183 :
    m9t02_05b_evBoxOk 8 ⟨8559, 8815, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_184 :
    m9t02_05b_evBoxOk 8 ⟨8815, 9071, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_185 :
    m9t02_05b_evBoxOk 8 ⟨9071, 9327, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_186 :
    m9t02_05b_evBoxOk 8 ⟨9327, 9583, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_187 :
    m9t02_05b_evBoxOk 8 ⟨9583, 9839, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_188 :
    m9t02_05b_evBoxOk 8 ⟨9839, 10095, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_189 :
    m9t02_05b_evBoxOk 8 ⟨10095, 10351, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_190 :
    m9t02_05b_evBoxOk 8 ⟨10351, 10607, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_191 :
    m9t02_05b_evBoxOk 8 ⟨10607, 10863, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_192 :
    m9t02_05b_evBoxOk 8 ⟨10863, 11119, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_193 :
    m9t02_05b_evBoxOk 8 ⟨11119, 11375, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_194 :
    m9t02_05b_evBoxOk 8 ⟨11375, 11631, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_195 :
    m9t02_05b_evBoxOk 8 ⟨11631, 11887, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_196 :
    m9t02_05b_evBoxOk 8 ⟨11887, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t02_05b_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_m11 m9t02_05b_m12 m9t02_05b_m22
      m9t02_05b_m11Col m9t02_05b_m12Col m9t02_05b_m22Col
      m9t02_05b_hsI m9t02_05b_hσI m9t02_05b_heI
      8 48 1
      2703 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_m11 m9t02_05b_m12 m9t02_05b_m22
      m9t02_05b_m11Col m9t02_05b_m12Col m9t02_05b_m22Col
      m9t02_05b_hsI m9t02_05b_hσI m9t02_05b_heI
      8 48 1
      9 1 (m9t02_05b_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_59 <|
  hr
private theorem m9t02_05b_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_m11 m9t02_05b_m12 m9t02_05b_m22
      m9t02_05b_m11Col m9t02_05b_m12Col m9t02_05b_m22Col
      m9t02_05b_hsI m9t02_05b_hσI m9t02_05b_heI
      8 48 1
      3503 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_m11 m9t02_05b_m12 m9t02_05b_m22
      m9t02_05b_m11Col m9t02_05b_m12Col m9t02_05b_m22Col
      m9t02_05b_hsI m9t02_05b_hσI m9t02_05b_heI
      8 48 1
      2703 256 (m9t02_05b_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_119 <|
  hr
private theorem m9t02_05b_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_m11 m9t02_05b_m12 m9t02_05b_m22
      m9t02_05b_m11Col m9t02_05b_m12Col m9t02_05b_m22Col
      m9t02_05b_hsI m9t02_05b_hσI m9t02_05b_heI
      8 48 1
      7919 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_m11 m9t02_05b_m12 m9t02_05b_m22
      m9t02_05b_m11Col m9t02_05b_m12Col m9t02_05b_m22Col
      m9t02_05b_hsI m9t02_05b_hσI m9t02_05b_heI
      8 48 1
      3503 256 (m9t02_05b_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_179 <|
  hr
private theorem m9t02_05b_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_m11 m9t02_05b_m12 m9t02_05b_m22
      m9t02_05b_m11Col m9t02_05b_m12Col m9t02_05b_m22Col
      m9t02_05b_hsI m9t02_05b_hσI m9t02_05b_heI
      8 48 1
      7919 256 m9t02_05b_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_ev8_196 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t02_05b_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_m11 m9t02_05b_m12 m9t02_05b_m22
      m9t02_05b_m11Col m9t02_05b_m12Col m9t02_05b_m22Col
      m9t02_05b_hsI m9t02_05b_hσI m9t02_05b_heI
      8 48 1
      9 1 m9t02_05b_ev8_boxes = true :=
  m9t02_05b_ev8_ok_s0 <|
  m9t02_05b_ev8_ok_s1 <|
  m9t02_05b_ev8_ok_s2 <|
  m9t02_05b_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
