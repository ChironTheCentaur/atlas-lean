/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0207bCore

/-!
# Mixed Even Chunk 4 for `[0.5165,0.517]x[1.3875,1.388]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9t02_07b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_07b_ev8_0 :
    m9t02_07b_evBoxOk 8 ⟨2304, 2305, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_1 :
    m9t02_07b_evBoxOk 8 ⟨2305, 2307, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_2 :
    m9t02_07b_evBoxOk 8 ⟨2307, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_3 :
    m9t02_07b_evBoxOk 8 ⟨2309, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_4 :
    m9t02_07b_evBoxOk 8 ⟨2311, 2315, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_5 :
    m9t02_07b_evBoxOk 8 ⟨2315, 2319, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_6 :
    m9t02_07b_evBoxOk 8 ⟨2319, 2323, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_7 :
    m9t02_07b_evBoxOk 8 ⟨2323, 2327, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_8 :
    m9t02_07b_evBoxOk 8 ⟨2327, 2331, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_9 :
    m9t02_07b_evBoxOk 8 ⟨2331, 2335, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_10 :
    m9t02_07b_evBoxOk 8 ⟨2335, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_11 :
    m9t02_07b_evBoxOk 8 ⟨2339, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_12 :
    m9t02_07b_evBoxOk 8 ⟨2343, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_13 :
    m9t02_07b_evBoxOk 8 ⟨2347, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_14 :
    m9t02_07b_evBoxOk 8 ⟨2351, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_15 :
    m9t02_07b_evBoxOk 8 ⟨2355, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_16 :
    m9t02_07b_evBoxOk 8 ⟨2359, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_17 :
    m9t02_07b_evBoxOk 8 ⟨2363, 2371, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_18 :
    m9t02_07b_evBoxOk 8 ⟨2371, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_19 :
    m9t02_07b_evBoxOk 8 ⟨2379, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_20 :
    m9t02_07b_evBoxOk 8 ⟨2387, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_21 :
    m9t02_07b_evBoxOk 8 ⟨2395, 2403, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_22 :
    m9t02_07b_evBoxOk 8 ⟨2403, 2411, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_23 :
    m9t02_07b_evBoxOk 8 ⟨2411, 2419, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_24 :
    m9t02_07b_evBoxOk 8 ⟨2419, 2427, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_25 :
    m9t02_07b_evBoxOk 8 ⟨2427, 2435, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_26 :
    m9t02_07b_evBoxOk 8 ⟨2435, 2443, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_27 :
    m9t02_07b_evBoxOk 8 ⟨2443, 2451, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_28 :
    m9t02_07b_evBoxOk 8 ⟨2451, 2459, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_29 :
    m9t02_07b_evBoxOk 8 ⟨2459, 2467, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_30 :
    m9t02_07b_evBoxOk 8 ⟨2467, 2475, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_31 :
    m9t02_07b_evBoxOk 8 ⟨2475, 2483, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_32 :
    m9t02_07b_evBoxOk 8 ⟨2483, 2491, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_33 :
    m9t02_07b_evBoxOk 8 ⟨2491, 2499, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_34 :
    m9t02_07b_evBoxOk 8 ⟨2499, 2507, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_35 :
    m9t02_07b_evBoxOk 8 ⟨2507, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_36 :
    m9t02_07b_evBoxOk 8 ⟨2523, 2531, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_37 :
    m9t02_07b_evBoxOk 8 ⟨2531, 2539, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_38 :
    m9t02_07b_evBoxOk 8 ⟨2539, 2547, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_39 :
    m9t02_07b_evBoxOk 8 ⟨2547, 2555, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_40 :
    m9t02_07b_evBoxOk 8 ⟨2555, 2563, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_41 :
    m9t02_07b_evBoxOk 8 ⟨2563, 2571, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_42 :
    m9t02_07b_evBoxOk 8 ⟨2571, 2579, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_43 :
    m9t02_07b_evBoxOk 8 ⟨2579, 2587, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_44 :
    m9t02_07b_evBoxOk 8 ⟨2587, 2595, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_45 :
    m9t02_07b_evBoxOk 8 ⟨2595, 2603, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_46 :
    m9t02_07b_evBoxOk 8 ⟨2603, 2611, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_47 :
    m9t02_07b_evBoxOk 8 ⟨2611, 2619, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_48 :
    m9t02_07b_evBoxOk 8 ⟨2619, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_49 :
    m9t02_07b_evBoxOk 8 ⟨2627, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_50 :
    m9t02_07b_evBoxOk 8 ⟨2635, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_51 :
    m9t02_07b_evBoxOk 8 ⟨2643, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_52 :
    m9t02_07b_evBoxOk 8 ⟨2651, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_53 :
    m9t02_07b_evBoxOk 8 ⟨2659, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_54 :
    m9t02_07b_evBoxOk 8 ⟨2667, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_55 :
    m9t02_07b_evBoxOk 8 ⟨2675, 2683, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_56 :
    m9t02_07b_evBoxOk 8 ⟨2683, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_57 :
    m9t02_07b_evBoxOk 8 ⟨2687, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_58 :
    m9t02_07b_evBoxOk 8 ⟨2691, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_59 :
    m9t02_07b_evBoxOk 8 ⟨2695, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_60 :
    m9t02_07b_evBoxOk 8 ⟨2699, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_61 :
    m9t02_07b_evBoxOk 8 ⟨2703, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_62 :
    m9t02_07b_evBoxOk 8 ⟨2707, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_63 :
    m9t02_07b_evBoxOk 8 ⟨2711, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_64 :
    m9t02_07b_evBoxOk 8 ⟨2715, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_65 :
    m9t02_07b_evBoxOk 8 ⟨2719, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_66 :
    m9t02_07b_evBoxOk 8 ⟨2723, 2727, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_67 :
    m9t02_07b_evBoxOk 8 ⟨2727, 2731, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_68 :
    m9t02_07b_evBoxOk 8 ⟨2731, 2735, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_69 :
    m9t02_07b_evBoxOk 8 ⟨2735, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_70 :
    m9t02_07b_evBoxOk 8 ⟨2739, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_71 :
    m9t02_07b_evBoxOk 8 ⟨2743, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_72 :
    m9t02_07b_evBoxOk 8 ⟨2747, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_73 :
    m9t02_07b_evBoxOk 8 ⟨2751, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_74 :
    m9t02_07b_evBoxOk 8 ⟨2755, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_75 :
    m9t02_07b_evBoxOk 8 ⟨2759, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_76 :
    m9t02_07b_evBoxOk 8 ⟨2763, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_77 :
    m9t02_07b_evBoxOk 8 ⟨2767, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_78 :
    m9t02_07b_evBoxOk 8 ⟨2771, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_79 :
    m9t02_07b_evBoxOk 8 ⟨2775, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_80 :
    m9t02_07b_evBoxOk 8 ⟨2779, 2787, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_81 :
    m9t02_07b_evBoxOk 8 ⟨2787, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_82 :
    m9t02_07b_evBoxOk 8 ⟨2795, 2803, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_83 :
    m9t02_07b_evBoxOk 8 ⟨2803, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_84 :
    m9t02_07b_evBoxOk 8 ⟨2811, 2819, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_85 :
    m9t02_07b_evBoxOk 8 ⟨2819, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_86 :
    m9t02_07b_evBoxOk 8 ⟨2827, 2835, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_87 :
    m9t02_07b_evBoxOk 8 ⟨2835, 2843, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_88 :
    m9t02_07b_evBoxOk 8 ⟨2843, 2851, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_89 :
    m9t02_07b_evBoxOk 8 ⟨2851, 2859, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_90 :
    m9t02_07b_evBoxOk 8 ⟨2859, 2867, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_91 :
    m9t02_07b_evBoxOk 8 ⟨2867, 2875, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_92 :
    m9t02_07b_evBoxOk 8 ⟨2875, 2883, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_93 :
    m9t02_07b_evBoxOk 8 ⟨2883, 2899, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_94 :
    m9t02_07b_evBoxOk 8 ⟨2899, 2915, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_95 :
    m9t02_07b_evBoxOk 8 ⟨2915, 2931, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_96 :
    m9t02_07b_evBoxOk 8 ⟨2931, 2947, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_97 :
    m9t02_07b_evBoxOk 8 ⟨2947, 2963, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_98 :
    m9t02_07b_evBoxOk 8 ⟨2963, 2979, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_99 :
    m9t02_07b_evBoxOk 8 ⟨2979, 2995, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_100 :
    m9t02_07b_evBoxOk 8 ⟨2995, 3011, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_101 :
    m9t02_07b_evBoxOk 8 ⟨3011, 3027, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_102 :
    m9t02_07b_evBoxOk 8 ⟨3027, 3043, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_103 :
    m9t02_07b_evBoxOk 8 ⟨3043, 3059, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_104 :
    m9t02_07b_evBoxOk 8 ⟨3059, 3075, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_105 :
    m9t02_07b_evBoxOk 8 ⟨3075, 3091, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_106 :
    m9t02_07b_evBoxOk 8 ⟨3091, 3107, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_107 :
    m9t02_07b_evBoxOk 8 ⟨3107, 3123, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_108 :
    m9t02_07b_evBoxOk 8 ⟨3123, 3139, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_109 :
    m9t02_07b_evBoxOk 8 ⟨3139, 3155, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_110 :
    m9t02_07b_evBoxOk 8 ⟨3155, 3171, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_111 :
    m9t02_07b_evBoxOk 8 ⟨3171, 3187, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_112 :
    m9t02_07b_evBoxOk 8 ⟨3187, 3219, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_113 :
    m9t02_07b_evBoxOk 8 ⟨3219, 3251, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_114 :
    m9t02_07b_evBoxOk 8 ⟨3251, 3283, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_115 :
    m9t02_07b_evBoxOk 8 ⟨3283, 3315, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_116 :
    m9t02_07b_evBoxOk 8 ⟨3315, 3347, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_117 :
    m9t02_07b_evBoxOk 8 ⟨3347, 3379, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_118 :
    m9t02_07b_evBoxOk 8 ⟨3379, 3411, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_119 :
    m9t02_07b_evBoxOk 8 ⟨3411, 3443, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_120 :
    m9t02_07b_evBoxOk 8 ⟨3443, 3475, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_121 :
    m9t02_07b_evBoxOk 8 ⟨3475, 3507, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_122 :
    m9t02_07b_evBoxOk 8 ⟨3507, 3539, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_123 :
    m9t02_07b_evBoxOk 8 ⟨3539, 3571, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_124 :
    m9t02_07b_evBoxOk 8 ⟨3571, 3603, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_125 :
    m9t02_07b_evBoxOk 8 ⟨3603, 3635, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_126 :
    m9t02_07b_evBoxOk 8 ⟨3635, 3667, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_127 :
    m9t02_07b_evBoxOk 8 ⟨3667, 3699, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_128 :
    m9t02_07b_evBoxOk 8 ⟨3699, 3731, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_129 :
    m9t02_07b_evBoxOk 8 ⟨3731, 3763, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_130 :
    m9t02_07b_evBoxOk 8 ⟨3763, 3795, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_131 :
    m9t02_07b_evBoxOk 8 ⟨3795, 3827, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_132 :
    m9t02_07b_evBoxOk 8 ⟨3827, 3859, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_133 :
    m9t02_07b_evBoxOk 8 ⟨3859, 3891, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_134 :
    m9t02_07b_evBoxOk 8 ⟨3891, 3923, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_135 :
    m9t02_07b_evBoxOk 8 ⟨3923, 3955, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_136 :
    m9t02_07b_evBoxOk 8 ⟨3955, 3987, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_137 :
    m9t02_07b_evBoxOk 8 ⟨3987, 4019, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_138 :
    m9t02_07b_evBoxOk 8 ⟨4019, 4051, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_139 :
    m9t02_07b_evBoxOk 8 ⟨4051, 4083, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_140 :
    m9t02_07b_evBoxOk 8 ⟨4083, 4147, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_141 :
    m9t02_07b_evBoxOk 8 ⟨4147, 4211, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_142 :
    m9t02_07b_evBoxOk 8 ⟨4211, 4275, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_143 :
    m9t02_07b_evBoxOk 8 ⟨4275, 4339, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_144 :
    m9t02_07b_evBoxOk 8 ⟨4339, 4403, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_145 :
    m9t02_07b_evBoxOk 8 ⟨4403, 4467, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_146 :
    m9t02_07b_evBoxOk 8 ⟨4467, 4531, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_147 :
    m9t02_07b_evBoxOk 8 ⟨4531, 4595, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_148 :
    m9t02_07b_evBoxOk 8 ⟨4595, 4659, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_149 :
    m9t02_07b_evBoxOk 8 ⟨4659, 4723, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_150 :
    m9t02_07b_evBoxOk 8 ⟨4723, 4787, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_151 :
    m9t02_07b_evBoxOk 8 ⟨4787, 4851, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_152 :
    m9t02_07b_evBoxOk 8 ⟨4851, 4915, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_153 :
    m9t02_07b_evBoxOk 8 ⟨4915, 4979, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_154 :
    m9t02_07b_evBoxOk 8 ⟨4979, 5043, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_155 :
    m9t02_07b_evBoxOk 8 ⟨5043, 5107, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_156 :
    m9t02_07b_evBoxOk 8 ⟨5107, 5171, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_157 :
    m9t02_07b_evBoxOk 8 ⟨5171, 5235, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_158 :
    m9t02_07b_evBoxOk 8 ⟨5235, 5299, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_159 :
    m9t02_07b_evBoxOk 8 ⟨5299, 5363, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_160 :
    m9t02_07b_evBoxOk 8 ⟨5363, 5427, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_161 :
    m9t02_07b_evBoxOk 8 ⟨5427, 5491, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_162 :
    m9t02_07b_evBoxOk 8 ⟨5491, 5555, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_163 :
    m9t02_07b_evBoxOk 8 ⟨5555, 5619, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_164 :
    m9t02_07b_evBoxOk 8 ⟨5619, 5747, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_165 :
    m9t02_07b_evBoxOk 8 ⟨5747, 5875, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_166 :
    m9t02_07b_evBoxOk 8 ⟨5875, 6003, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_167 :
    m9t02_07b_evBoxOk 8 ⟨6003, 6131, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_168 :
    m9t02_07b_evBoxOk 8 ⟨6131, 6259, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_169 :
    m9t02_07b_evBoxOk 8 ⟨6259, 6387, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_170 :
    m9t02_07b_evBoxOk 8 ⟨6387, 6515, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_171 :
    m9t02_07b_evBoxOk 8 ⟨6515, 6643, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_172 :
    m9t02_07b_evBoxOk 8 ⟨6643, 6771, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_173 :
    m9t02_07b_evBoxOk 8 ⟨6771, 6899, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_174 :
    m9t02_07b_evBoxOk 8 ⟨6899, 7027, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_175 :
    m9t02_07b_evBoxOk 8 ⟨7027, 7155, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_176 :
    m9t02_07b_evBoxOk 8 ⟨7155, 7283, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_177 :
    m9t02_07b_evBoxOk 8 ⟨7283, 7411, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_178 :
    m9t02_07b_evBoxOk 8 ⟨7411, 7539, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_179 :
    m9t02_07b_evBoxOk 8 ⟨7539, 7667, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_180 :
    m9t02_07b_evBoxOk 8 ⟨7667, 7795, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_181 :
    m9t02_07b_evBoxOk 8 ⟨7795, 7923, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_182 :
    m9t02_07b_evBoxOk 8 ⟨7923, 8051, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_183 :
    m9t02_07b_evBoxOk 8 ⟨8051, 8307, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_184 :
    m9t02_07b_evBoxOk 8 ⟨8307, 8563, 256, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_185 :
    m9t02_07b_evBoxOk 8 ⟨8563, 8819, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_186 :
    m9t02_07b_evBoxOk 8 ⟨8819, 9075, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_187 :
    m9t02_07b_evBoxOk 8 ⟨9075, 9331, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_188 :
    m9t02_07b_evBoxOk 8 ⟨9331, 9587, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_189 :
    m9t02_07b_evBoxOk 8 ⟨9587, 9843, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_190 :
    m9t02_07b_evBoxOk 8 ⟨9843, 10099, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_191 :
    m9t02_07b_evBoxOk 8 ⟨10099, 10355, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_192 :
    m9t02_07b_evBoxOk 8 ⟨10355, 10611, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_193 :
    m9t02_07b_evBoxOk 8 ⟨10611, 10867, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_194 :
    m9t02_07b_evBoxOk 8 ⟨10867, 11123, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_195 :
    m9t02_07b_evBoxOk 8 ⟨11123, 11379, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_196 :
    m9t02_07b_evBoxOk 8 ⟨11379, 11635, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_197 :
    m9t02_07b_evBoxOk 8 ⟨11635, 11891, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_198 :
    m9t02_07b_evBoxOk 8 ⟨11891, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t02_07b_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_m11 m9t02_07b_m12 m9t02_07b_m22
      m9t02_07b_m11Col m9t02_07b_m12Col m9t02_07b_m22Col
      m9t02_07b_hsI m9t02_07b_hσI m9t02_07b_heI
      8 48 1
      2699 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_m11 m9t02_07b_m12 m9t02_07b_m22
      m9t02_07b_m11Col m9t02_07b_m12Col m9t02_07b_m22Col
      m9t02_07b_hsI m9t02_07b_hσI m9t02_07b_heI
      8 48 1
      9 1 (m9t02_07b_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_59 <|
  hr
private theorem m9t02_07b_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_m11 m9t02_07b_m12 m9t02_07b_m22
      m9t02_07b_m11Col m9t02_07b_m12Col m9t02_07b_m22Col
      m9t02_07b_hsI m9t02_07b_hσI m9t02_07b_heI
      8 48 1
      3443 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_m11 m9t02_07b_m12 m9t02_07b_m22
      m9t02_07b_m11Col m9t02_07b_m12Col m9t02_07b_m22Col
      m9t02_07b_hsI m9t02_07b_hσI m9t02_07b_heI
      8 48 1
      2699 256 (m9t02_07b_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_119 <|
  hr
private theorem m9t02_07b_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_m11 m9t02_07b_m12 m9t02_07b_m22
      m9t02_07b_m11Col m9t02_07b_m12Col m9t02_07b_m22Col
      m9t02_07b_hsI m9t02_07b_hσI m9t02_07b_heI
      8 48 1
      7667 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_m11 m9t02_07b_m12 m9t02_07b_m22
      m9t02_07b_m11Col m9t02_07b_m12Col m9t02_07b_m22Col
      m9t02_07b_hsI m9t02_07b_hσI m9t02_07b_heI
      8 48 1
      3443 256 (m9t02_07b_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_179 <|
  hr
private theorem m9t02_07b_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_m11 m9t02_07b_m12 m9t02_07b_m22
      m9t02_07b_m11Col m9t02_07b_m12Col m9t02_07b_m22Col
      m9t02_07b_hsI m9t02_07b_hσI m9t02_07b_heI
      8 48 1
      7667 256 m9t02_07b_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t02_07b_ev8_198 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t02_07b_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_07b_m11 m9t02_07b_m12 m9t02_07b_m22
      m9t02_07b_m11Col m9t02_07b_m12Col m9t02_07b_m22Col
      m9t02_07b_hsI m9t02_07b_hσI m9t02_07b_heI
      8 48 1
      9 1 m9t02_07b_ev8_boxes = true :=
  m9t02_07b_ev8_ok_s0 <|
  m9t02_07b_ev8_ok_s1 <|
  m9t02_07b_ev8_ok_s2 <|
  m9t02_07b_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
