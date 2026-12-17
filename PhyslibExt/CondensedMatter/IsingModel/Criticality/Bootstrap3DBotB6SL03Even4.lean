/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL03Core

/-!
# Mixed Even Chunk 4 for `[0.51805,0.5184]x[1.39675,1.397]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `b6sl_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_03_ev8_0 :
    b6sl_03_evBoxOk 8 ⟨2304, 2305, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_1 :
    b6sl_03_evBoxOk 8 ⟨2305, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_2 :
    b6sl_03_evBoxOk 8 ⟨2307, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_3 :
    b6sl_03_evBoxOk 8 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_4 :
    b6sl_03_evBoxOk 8 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_5 :
    b6sl_03_evBoxOk 8 ⟨2327, 2335, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_6 :
    b6sl_03_evBoxOk 8 ⟨2335, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_7 :
    b6sl_03_evBoxOk 8 ⟨2339, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_8 :
    b6sl_03_evBoxOk 8 ⟨2343, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_9 :
    b6sl_03_evBoxOk 8 ⟨2347, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_10 :
    b6sl_03_evBoxOk 8 ⟨2351, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_11 :
    b6sl_03_evBoxOk 8 ⟨2355, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_12 :
    b6sl_03_evBoxOk 8 ⟨2359, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_13 :
    b6sl_03_evBoxOk 8 ⟨2363, 2367, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_14 :
    b6sl_03_evBoxOk 8 ⟨2367, 2371, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_15 :
    b6sl_03_evBoxOk 8 ⟨2371, 2375, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_16 :
    b6sl_03_evBoxOk 8 ⟨2375, 2379, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_17 :
    b6sl_03_evBoxOk 8 ⟨2379, 2383, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_18 :
    b6sl_03_evBoxOk 8 ⟨2383, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_19 :
    b6sl_03_evBoxOk 8 ⟨2387, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_20 :
    b6sl_03_evBoxOk 8 ⟨2391, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_21 :
    b6sl_03_evBoxOk 8 ⟨2395, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_22 :
    b6sl_03_evBoxOk 8 ⟨2399, 2403, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_23 :
    b6sl_03_evBoxOk 8 ⟨2403, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_24 :
    b6sl_03_evBoxOk 8 ⟨2407, 2411, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_25 :
    b6sl_03_evBoxOk 8 ⟨2411, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_26 :
    b6sl_03_evBoxOk 8 ⟨2415, 2419, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_27 :
    b6sl_03_evBoxOk 8 ⟨2419, 2427, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_28 :
    b6sl_03_evBoxOk 8 ⟨2427, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_29 :
    b6sl_03_evBoxOk 8 ⟨2435, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_30 :
    b6sl_03_evBoxOk 8 ⟨2443, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_31 :
    b6sl_03_evBoxOk 8 ⟨2451, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_32 :
    b6sl_03_evBoxOk 8 ⟨2459, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_33 :
    b6sl_03_evBoxOk 8 ⟨2467, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_34 :
    b6sl_03_evBoxOk 8 ⟨2475, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_35 :
    b6sl_03_evBoxOk 8 ⟨2483, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_36 :
    b6sl_03_evBoxOk 8 ⟨2491, 2499, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_37 :
    b6sl_03_evBoxOk 8 ⟨2499, 2507, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_38 :
    b6sl_03_evBoxOk 8 ⟨2507, 2515, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_39 :
    b6sl_03_evBoxOk 8 ⟨2515, 2523, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_40 :
    b6sl_03_evBoxOk 8 ⟨2523, 2531, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_41 :
    b6sl_03_evBoxOk 8 ⟨2531, 2539, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_42 :
    b6sl_03_evBoxOk 8 ⟨2539, 2547, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_43 :
    b6sl_03_evBoxOk 8 ⟨2547, 2555, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_44 :
    b6sl_03_evBoxOk 8 ⟨2555, 2563, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_45 :
    b6sl_03_evBoxOk 8 ⟨2563, 2571, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_46 :
    b6sl_03_evBoxOk 8 ⟨2571, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_47 :
    b6sl_03_evBoxOk 8 ⟨2579, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_48 :
    b6sl_03_evBoxOk 8 ⟨2587, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_49 :
    b6sl_03_evBoxOk 8 ⟨2595, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_50 :
    b6sl_03_evBoxOk 8 ⟨2603, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_51 :
    b6sl_03_evBoxOk 8 ⟨2611, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_52 :
    b6sl_03_evBoxOk 8 ⟨2619, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_53 :
    b6sl_03_evBoxOk 8 ⟨2627, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_54 :
    b6sl_03_evBoxOk 8 ⟨2635, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_55 :
    b6sl_03_evBoxOk 8 ⟨2643, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_56 :
    b6sl_03_evBoxOk 8 ⟨2651, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_57 :
    b6sl_03_evBoxOk 8 ⟨2659, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_58 :
    b6sl_03_evBoxOk 8 ⟨2667, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_59 :
    b6sl_03_evBoxOk 8 ⟨2675, 2683, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_60 :
    b6sl_03_evBoxOk 8 ⟨2683, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_61 :
    b6sl_03_evBoxOk 8 ⟨2687, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_62 :
    b6sl_03_evBoxOk 8 ⟨2691, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_63 :
    b6sl_03_evBoxOk 8 ⟨2695, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_64 :
    b6sl_03_evBoxOk 8 ⟨2699, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_65 :
    b6sl_03_evBoxOk 8 ⟨2703, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_66 :
    b6sl_03_evBoxOk 8 ⟨2707, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_67 :
    b6sl_03_evBoxOk 8 ⟨2711, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_68 :
    b6sl_03_evBoxOk 8 ⟨2715, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_69 :
    b6sl_03_evBoxOk 8 ⟨2719, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_70 :
    b6sl_03_evBoxOk 8 ⟨2723, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_71 :
    b6sl_03_evBoxOk 8 ⟨2727, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_72 :
    b6sl_03_evBoxOk 8 ⟨2731, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_73 :
    b6sl_03_evBoxOk 8 ⟨2735, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_74 :
    b6sl_03_evBoxOk 8 ⟨2739, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_75 :
    b6sl_03_evBoxOk 8 ⟨2743, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_76 :
    b6sl_03_evBoxOk 8 ⟨2747, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_77 :
    b6sl_03_evBoxOk 8 ⟨2751, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_78 :
    b6sl_03_evBoxOk 8 ⟨2755, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_79 :
    b6sl_03_evBoxOk 8 ⟨2759, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_80 :
    b6sl_03_evBoxOk 8 ⟨2763, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_81 :
    b6sl_03_evBoxOk 8 ⟨2767, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_82 :
    b6sl_03_evBoxOk 8 ⟨2771, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_83 :
    b6sl_03_evBoxOk 8 ⟨2775, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_84 :
    b6sl_03_evBoxOk 8 ⟨2779, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_85 :
    b6sl_03_evBoxOk 8 ⟨2783, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_86 :
    b6sl_03_evBoxOk 8 ⟨2787, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_87 :
    b6sl_03_evBoxOk 8 ⟨2791, 2799, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_88 :
    b6sl_03_evBoxOk 8 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_89 :
    b6sl_03_evBoxOk 8 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_90 :
    b6sl_03_evBoxOk 8 ⟨2815, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_91 :
    b6sl_03_evBoxOk 8 ⟨2823, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_92 :
    b6sl_03_evBoxOk 8 ⟨2831, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_93 :
    b6sl_03_evBoxOk 8 ⟨2839, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_94 :
    b6sl_03_evBoxOk 8 ⟨2847, 2855, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_95 :
    b6sl_03_evBoxOk 8 ⟨2855, 2863, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_96 :
    b6sl_03_evBoxOk 8 ⟨2863, 2871, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_97 :
    b6sl_03_evBoxOk 8 ⟨2871, 2879, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_98 :
    b6sl_03_evBoxOk 8 ⟨2879, 2887, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_99 :
    b6sl_03_evBoxOk 8 ⟨2887, 2895, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_100 :
    b6sl_03_evBoxOk 8 ⟨2895, 2903, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_101 :
    b6sl_03_evBoxOk 8 ⟨2903, 2919, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_102 :
    b6sl_03_evBoxOk 8 ⟨2919, 2935, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_103 :
    b6sl_03_evBoxOk 8 ⟨2935, 2951, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_104 :
    b6sl_03_evBoxOk 8 ⟨2951, 2967, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_105 :
    b6sl_03_evBoxOk 8 ⟨2967, 2983, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_106 :
    b6sl_03_evBoxOk 8 ⟨2983, 2999, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_107 :
    b6sl_03_evBoxOk 8 ⟨2999, 3015, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_108 :
    b6sl_03_evBoxOk 8 ⟨3015, 3031, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_109 :
    b6sl_03_evBoxOk 8 ⟨3031, 3047, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_110 :
    b6sl_03_evBoxOk 8 ⟨3047, 3063, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_111 :
    b6sl_03_evBoxOk 8 ⟨3063, 3079, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_112 :
    b6sl_03_evBoxOk 8 ⟨3079, 3095, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_113 :
    b6sl_03_evBoxOk 8 ⟨3095, 3111, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_114 :
    b6sl_03_evBoxOk 8 ⟨3111, 3127, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_115 :
    b6sl_03_evBoxOk 8 ⟨3127, 3143, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_116 :
    b6sl_03_evBoxOk 8 ⟨3143, 3159, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_117 :
    b6sl_03_evBoxOk 8 ⟨3159, 3175, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_118 :
    b6sl_03_evBoxOk 8 ⟨3175, 3191, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_119 :
    b6sl_03_evBoxOk 8 ⟨3191, 3207, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_120 :
    b6sl_03_evBoxOk 8 ⟨3207, 3223, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_121 :
    b6sl_03_evBoxOk 8 ⟨3223, 3255, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_122 :
    b6sl_03_evBoxOk 8 ⟨3255, 3287, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_123 :
    b6sl_03_evBoxOk 8 ⟨3287, 3319, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_124 :
    b6sl_03_evBoxOk 8 ⟨3319, 3351, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_125 :
    b6sl_03_evBoxOk 8 ⟨3351, 3383, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_126 :
    b6sl_03_evBoxOk 8 ⟨3383, 3415, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_127 :
    b6sl_03_evBoxOk 8 ⟨3415, 3447, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_128 :
    b6sl_03_evBoxOk 8 ⟨3447, 3479, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_129 :
    b6sl_03_evBoxOk 8 ⟨3479, 3511, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_130 :
    b6sl_03_evBoxOk 8 ⟨3511, 3543, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_131 :
    b6sl_03_evBoxOk 8 ⟨3543, 3575, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_132 :
    b6sl_03_evBoxOk 8 ⟨3575, 3607, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_133 :
    b6sl_03_evBoxOk 8 ⟨3607, 3639, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_134 :
    b6sl_03_evBoxOk 8 ⟨3639, 3671, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_135 :
    b6sl_03_evBoxOk 8 ⟨3671, 3703, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_136 :
    b6sl_03_evBoxOk 8 ⟨3703, 3735, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_137 :
    b6sl_03_evBoxOk 8 ⟨3735, 3767, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_138 :
    b6sl_03_evBoxOk 8 ⟨3767, 3799, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_139 :
    b6sl_03_evBoxOk 8 ⟨3799, 3831, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_140 :
    b6sl_03_evBoxOk 8 ⟨3831, 3863, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_141 :
    b6sl_03_evBoxOk 8 ⟨3863, 3895, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_142 :
    b6sl_03_evBoxOk 8 ⟨3895, 3927, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_143 :
    b6sl_03_evBoxOk 8 ⟨3927, 3959, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_144 :
    b6sl_03_evBoxOk 8 ⟨3959, 3991, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_145 :
    b6sl_03_evBoxOk 8 ⟨3991, 4023, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_146 :
    b6sl_03_evBoxOk 8 ⟨4023, 4055, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_147 :
    b6sl_03_evBoxOk 8 ⟨4055, 4087, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_148 :
    b6sl_03_evBoxOk 8 ⟨4087, 4119, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_149 :
    b6sl_03_evBoxOk 8 ⟨4119, 4151, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_150 :
    b6sl_03_evBoxOk 8 ⟨4151, 4183, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_151 :
    b6sl_03_evBoxOk 8 ⟨4183, 4215, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_152 :
    b6sl_03_evBoxOk 8 ⟨4215, 4247, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_153 :
    b6sl_03_evBoxOk 8 ⟨4247, 4279, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_154 :
    b6sl_03_evBoxOk 8 ⟨4279, 4311, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_155 :
    b6sl_03_evBoxOk 8 ⟨4311, 4343, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_156 :
    b6sl_03_evBoxOk 8 ⟨4343, 4407, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_157 :
    b6sl_03_evBoxOk 8 ⟨4407, 4471, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_158 :
    b6sl_03_evBoxOk 8 ⟨4471, 4535, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_159 :
    b6sl_03_evBoxOk 8 ⟨4535, 4599, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_160 :
    b6sl_03_evBoxOk 8 ⟨4599, 4663, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_161 :
    b6sl_03_evBoxOk 8 ⟨4663, 4727, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_162 :
    b6sl_03_evBoxOk 8 ⟨4727, 4791, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_163 :
    b6sl_03_evBoxOk 8 ⟨4791, 4855, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_164 :
    b6sl_03_evBoxOk 8 ⟨4855, 4919, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_165 :
    b6sl_03_evBoxOk 8 ⟨4919, 4983, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_166 :
    b6sl_03_evBoxOk 8 ⟨4983, 5047, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_167 :
    b6sl_03_evBoxOk 8 ⟨5047, 5111, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_168 :
    b6sl_03_evBoxOk 8 ⟨5111, 5175, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_169 :
    b6sl_03_evBoxOk 8 ⟨5175, 5239, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_170 :
    b6sl_03_evBoxOk 8 ⟨5239, 5303, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_171 :
    b6sl_03_evBoxOk 8 ⟨5303, 5367, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_172 :
    b6sl_03_evBoxOk 8 ⟨5367, 5431, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_173 :
    b6sl_03_evBoxOk 8 ⟨5431, 5495, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_174 :
    b6sl_03_evBoxOk 8 ⟨5495, 5559, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_175 :
    b6sl_03_evBoxOk 8 ⟨5559, 5623, 256, 14, 5, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_176 :
    b6sl_03_evBoxOk 8 ⟨5623, 5687, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_177 :
    b6sl_03_evBoxOk 8 ⟨5687, 5751, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_178 :
    b6sl_03_evBoxOk 8 ⟨5751, 5815, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_179 :
    b6sl_03_evBoxOk 8 ⟨5815, 5879, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_180 :
    b6sl_03_evBoxOk 8 ⟨5879, 5943, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_181 :
    b6sl_03_evBoxOk 8 ⟨5943, 6071, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_182 :
    b6sl_03_evBoxOk 8 ⟨6071, 6199, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_183 :
    b6sl_03_evBoxOk 8 ⟨6199, 6327, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_184 :
    b6sl_03_evBoxOk 8 ⟨6327, 6455, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_185 :
    b6sl_03_evBoxOk 8 ⟨6455, 6583, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_186 :
    b6sl_03_evBoxOk 8 ⟨6583, 6711, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_187 :
    b6sl_03_evBoxOk 8 ⟨6711, 6839, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_188 :
    b6sl_03_evBoxOk 8 ⟨6839, 6967, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_189 :
    b6sl_03_evBoxOk 8 ⟨6967, 7095, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_190 :
    b6sl_03_evBoxOk 8 ⟨7095, 7223, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_191 :
    b6sl_03_evBoxOk 8 ⟨7223, 7351, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_192 :
    b6sl_03_evBoxOk 8 ⟨7351, 7479, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_193 :
    b6sl_03_evBoxOk 8 ⟨7479, 7607, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_194 :
    b6sl_03_evBoxOk 8 ⟨7607, 7735, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_195 :
    b6sl_03_evBoxOk 8 ⟨7735, 7863, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_196 :
    b6sl_03_evBoxOk 8 ⟨7863, 7991, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_197 :
    b6sl_03_evBoxOk 8 ⟨7991, 8119, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_198 :
    b6sl_03_evBoxOk 8 ⟨8119, 8247, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_199 :
    b6sl_03_evBoxOk 8 ⟨8247, 8375, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_200 :
    b6sl_03_evBoxOk 8 ⟨8375, 8503, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_201 :
    b6sl_03_evBoxOk 8 ⟨8503, 8631, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_202 :
    b6sl_03_evBoxOk 8 ⟨8631, 8759, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_203 :
    b6sl_03_evBoxOk 8 ⟨8759, 9015, 256, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_204 :
    b6sl_03_evBoxOk 8 ⟨9015, 9271, 256, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_205 :
    b6sl_03_evBoxOk 8 ⟨9271, 9527, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_206 :
    b6sl_03_evBoxOk 8 ⟨9527, 9783, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_207 :
    b6sl_03_evBoxOk 8 ⟨9783, 10039, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_208 :
    b6sl_03_evBoxOk 8 ⟨10039, 10295, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_209 :
    b6sl_03_evBoxOk 8 ⟨10295, 10551, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_210 :
    b6sl_03_evBoxOk 8 ⟨10551, 10807, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_211 :
    b6sl_03_evBoxOk 8 ⟨10807, 11063, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_212 :
    b6sl_03_evBoxOk 8 ⟨11063, 11319, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_213 :
    b6sl_03_evBoxOk 8 ⟨11319, 11575, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_214 :
    b6sl_03_evBoxOk 8 ⟨11575, 11831, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_215 :
    b6sl_03_evBoxOk 8 ⟨23662, 24119, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_216 :
    b6sl_03_evBoxOk 8 ⟨24119, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      8 48 1
      2683 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      8 48 1
      9 1 (b6sl_03_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_59 <|
  hr
private theorem b6sl_03_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      8 48 1
      3207 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      8 48 1
      2683 256 (b6sl_03_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_119 <|
  hr
private theorem b6sl_03_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      8 48 1
      5879 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      8 48 1
      3207 256 (b6sl_03_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_179 <|
  hr
private theorem b6sl_03_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      8 48 1
      5879 256 b6sl_03_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev8_216 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6sl_03_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      8 48 1
      9 1 b6sl_03_ev8_boxes = true :=
  b6sl_03_ev8_ok_s0 <|
  b6sl_03_ev8_ok_s1 <|
  b6sl_03_ev8_ok_s2 <|
  b6sl_03_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
