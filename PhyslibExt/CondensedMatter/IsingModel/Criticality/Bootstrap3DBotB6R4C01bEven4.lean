/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C01bCore

/-!
# Mixed Even Chunk 4 for `[0.517175,0.51735]x[1.3988,1.399]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `b6r4c_01b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_01b_ev8_0 :
    b6r4c_01b_evBoxOk 8 ⟨1152, 1153, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_1 :
    b6r4c_01b_evBoxOk 8 ⟨1153, 1154, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_2 :
    b6r4c_01b_evBoxOk 8 ⟨2308, 2309, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_3 :
    b6r4c_01b_evBoxOk 8 ⟨2309, 2310, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_4 :
    b6r4c_01b_evBoxOk 8 ⟨2310, 2311, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_5 :
    b6r4c_01b_evBoxOk 8 ⟨2311, 2313, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_6 :
    b6r4c_01b_evBoxOk 8 ⟨2313, 2315, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_7 :
    b6r4c_01b_evBoxOk 8 ⟨2315, 2317, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_8 :
    b6r4c_01b_evBoxOk 8 ⟨2317, 2319, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_9 :
    b6r4c_01b_evBoxOk 8 ⟨2319, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_10 :
    b6r4c_01b_evBoxOk 8 ⟨2321, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_11 :
    b6r4c_01b_evBoxOk 8 ⟨2323, 2327, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_12 :
    b6r4c_01b_evBoxOk 8 ⟨2327, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_13 :
    b6r4c_01b_evBoxOk 8 ⟨2331, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_14 :
    b6r4c_01b_evBoxOk 8 ⟨2335, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_15 :
    b6r4c_01b_evBoxOk 8 ⟨2339, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_16 :
    b6r4c_01b_evBoxOk 8 ⟨2343, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_17 :
    b6r4c_01b_evBoxOk 8 ⟨2347, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_18 :
    b6r4c_01b_evBoxOk 8 ⟨2351, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_19 :
    b6r4c_01b_evBoxOk 8 ⟨2355, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_20 :
    b6r4c_01b_evBoxOk 8 ⟨2359, 2367, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_21 :
    b6r4c_01b_evBoxOk 8 ⟨2367, 2375, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_22 :
    b6r4c_01b_evBoxOk 8 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_23 :
    b6r4c_01b_evBoxOk 8 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_24 :
    b6r4c_01b_evBoxOk 8 ⟨2391, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_25 :
    b6r4c_01b_evBoxOk 8 ⟨2399, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_26 :
    b6r4c_01b_evBoxOk 8 ⟨2407, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_27 :
    b6r4c_01b_evBoxOk 8 ⟨2415, 2423, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_28 :
    b6r4c_01b_evBoxOk 8 ⟨2423, 2431, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_29 :
    b6r4c_01b_evBoxOk 8 ⟨2431, 2439, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_30 :
    b6r4c_01b_evBoxOk 8 ⟨2439, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_31 :
    b6r4c_01b_evBoxOk 8 ⟨2443, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_32 :
    b6r4c_01b_evBoxOk 8 ⟨2447, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_33 :
    b6r4c_01b_evBoxOk 8 ⟨2451, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_34 :
    b6r4c_01b_evBoxOk 8 ⟨2455, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_35 :
    b6r4c_01b_evBoxOk 8 ⟨2459, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_36 :
    b6r4c_01b_evBoxOk 8 ⟨2463, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_37 :
    b6r4c_01b_evBoxOk 8 ⟨2467, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_38 :
    b6r4c_01b_evBoxOk 8 ⟨2471, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_39 :
    b6r4c_01b_evBoxOk 8 ⟨2475, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_40 :
    b6r4c_01b_evBoxOk 8 ⟨2479, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_41 :
    b6r4c_01b_evBoxOk 8 ⟨2483, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_42 :
    b6r4c_01b_evBoxOk 8 ⟨2487, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_43 :
    b6r4c_01b_evBoxOk 8 ⟨2491, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_44 :
    b6r4c_01b_evBoxOk 8 ⟨2495, 2499, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_45 :
    b6r4c_01b_evBoxOk 8 ⟨2499, 2503, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_46 :
    b6r4c_01b_evBoxOk 8 ⟨2503, 2507, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_47 :
    b6r4c_01b_evBoxOk 8 ⟨2507, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_48 :
    b6r4c_01b_evBoxOk 8 ⟨2511, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_49 :
    b6r4c_01b_evBoxOk 8 ⟨2515, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_50 :
    b6r4c_01b_evBoxOk 8 ⟨2519, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_51 :
    b6r4c_01b_evBoxOk 8 ⟨2523, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_52 :
    b6r4c_01b_evBoxOk 8 ⟨2525, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_53 :
    b6r4c_01b_evBoxOk 8 ⟨2527, 2529, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_54 :
    b6r4c_01b_evBoxOk 8 ⟨2529, 2531, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_55 :
    b6r4c_01b_evBoxOk 8 ⟨2531, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_56 :
    b6r4c_01b_evBoxOk 8 ⟨2533, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_57 :
    b6r4c_01b_evBoxOk 8 ⟨2535, 2537, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_58 :
    b6r4c_01b_evBoxOk 8 ⟨2537, 2539, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_59 :
    b6r4c_01b_evBoxOk 8 ⟨2539, 2541, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_60 :
    b6r4c_01b_evBoxOk 8 ⟨2541, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_61 :
    b6r4c_01b_evBoxOk 8 ⟨2543, 2545, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_62 :
    b6r4c_01b_evBoxOk 8 ⟨2545, 2547, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_63 :
    b6r4c_01b_evBoxOk 8 ⟨2547, 2549, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_64 :
    b6r4c_01b_evBoxOk 8 ⟨2549, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_65 :
    b6r4c_01b_evBoxOk 8 ⟨2551, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_66 :
    b6r4c_01b_evBoxOk 8 ⟨2555, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_67 :
    b6r4c_01b_evBoxOk 8 ⟨2559, 2563, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_68 :
    b6r4c_01b_evBoxOk 8 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_69 :
    b6r4c_01b_evBoxOk 8 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_70 :
    b6r4c_01b_evBoxOk 8 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_71 :
    b6r4c_01b_evBoxOk 8 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_72 :
    b6r4c_01b_evBoxOk 8 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_73 :
    b6r4c_01b_evBoxOk 8 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_74 :
    b6r4c_01b_evBoxOk 8 ⟨2587, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_75 :
    b6r4c_01b_evBoxOk 8 ⟨2591, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_76 :
    b6r4c_01b_evBoxOk 8 ⟨2595, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_77 :
    b6r4c_01b_evBoxOk 8 ⟨2599, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_78 :
    b6r4c_01b_evBoxOk 8 ⟨2603, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_79 :
    b6r4c_01b_evBoxOk 8 ⟨2607, 2615, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_80 :
    b6r4c_01b_evBoxOk 8 ⟨2615, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_81 :
    b6r4c_01b_evBoxOk 8 ⟨2623, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_82 :
    b6r4c_01b_evBoxOk 8 ⟨2631, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_83 :
    b6r4c_01b_evBoxOk 8 ⟨2639, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_84 :
    b6r4c_01b_evBoxOk 8 ⟨2647, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_85 :
    b6r4c_01b_evBoxOk 8 ⟨2655, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_86 :
    b6r4c_01b_evBoxOk 8 ⟨2663, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_87 :
    b6r4c_01b_evBoxOk 8 ⟨2671, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_88 :
    b6r4c_01b_evBoxOk 8 ⟨2679, 2687, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_89 :
    b6r4c_01b_evBoxOk 8 ⟨2687, 2695, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_90 :
    b6r4c_01b_evBoxOk 8 ⟨2695, 2703, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_91 :
    b6r4c_01b_evBoxOk 8 ⟨2703, 2711, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_92 :
    b6r4c_01b_evBoxOk 8 ⟨2711, 2719, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_93 :
    b6r4c_01b_evBoxOk 8 ⟨2719, 2727, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_94 :
    b6r4c_01b_evBoxOk 8 ⟨2727, 2735, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_95 :
    b6r4c_01b_evBoxOk 8 ⟨2735, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_96 :
    b6r4c_01b_evBoxOk 8 ⟨2743, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_97 :
    b6r4c_01b_evBoxOk 8 ⟨2751, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_98 :
    b6r4c_01b_evBoxOk 8 ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_99 :
    b6r4c_01b_evBoxOk 8 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_100 :
    b6r4c_01b_evBoxOk 8 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_101 :
    b6r4c_01b_evBoxOk 8 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_102 :
    b6r4c_01b_evBoxOk 8 ⟨2791, 2799, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_103 :
    b6r4c_01b_evBoxOk 8 ⟨2799, 2803, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_104 :
    b6r4c_01b_evBoxOk 8 ⟨2803, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_105 :
    b6r4c_01b_evBoxOk 8 ⟨2807, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_106 :
    b6r4c_01b_evBoxOk 8 ⟨2811, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_107 :
    b6r4c_01b_evBoxOk 8 ⟨2815, 2819, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_108 :
    b6r4c_01b_evBoxOk 8 ⟨2819, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_109 :
    b6r4c_01b_evBoxOk 8 ⟨2823, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_110 :
    b6r4c_01b_evBoxOk 8 ⟨2827, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_111 :
    b6r4c_01b_evBoxOk 8 ⟨2831, 2835, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_112 :
    b6r4c_01b_evBoxOk 8 ⟨2835, 2839, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_113 :
    b6r4c_01b_evBoxOk 8 ⟨2839, 2843, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_114 :
    b6r4c_01b_evBoxOk 8 ⟨2843, 2845, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_115 :
    b6r4c_01b_evBoxOk 8 ⟨2845, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_116 :
    b6r4c_01b_evBoxOk 8 ⟨2847, 2849, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_117 :
    b6r4c_01b_evBoxOk 8 ⟨2849, 2851, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_118 :
    b6r4c_01b_evBoxOk 8 ⟨2851, 2853, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_119 :
    b6r4c_01b_evBoxOk 8 ⟨2853, 2855, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_120 :
    b6r4c_01b_evBoxOk 8 ⟨2855, 2857, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_121 :
    b6r4c_01b_evBoxOk 8 ⟨2857, 2859, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_122 :
    b6r4c_01b_evBoxOk 8 ⟨2859, 2861, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_123 :
    b6r4c_01b_evBoxOk 8 ⟨2861, 2863, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_124 :
    b6r4c_01b_evBoxOk 8 ⟨2863, 2865, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_125 :
    b6r4c_01b_evBoxOk 8 ⟨2865, 2867, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_126 :
    b6r4c_01b_evBoxOk 8 ⟨2867, 2869, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_127 :
    b6r4c_01b_evBoxOk 8 ⟨2869, 2871, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_128 :
    b6r4c_01b_evBoxOk 8 ⟨2871, 2873, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_129 :
    b6r4c_01b_evBoxOk 8 ⟨2873, 2875, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_130 :
    b6r4c_01b_evBoxOk 8 ⟨2875, 2879, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_131 :
    b6r4c_01b_evBoxOk 8 ⟨2879, 2883, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_132 :
    b6r4c_01b_evBoxOk 8 ⟨2883, 2887, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_133 :
    b6r4c_01b_evBoxOk 8 ⟨2887, 2891, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_134 :
    b6r4c_01b_evBoxOk 8 ⟨2891, 2895, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_135 :
    b6r4c_01b_evBoxOk 8 ⟨2895, 2899, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_136 :
    b6r4c_01b_evBoxOk 8 ⟨2899, 2903, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_137 :
    b6r4c_01b_evBoxOk 8 ⟨2903, 2907, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_138 :
    b6r4c_01b_evBoxOk 8 ⟨2907, 2911, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_139 :
    b6r4c_01b_evBoxOk 8 ⟨2911, 2919, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_140 :
    b6r4c_01b_evBoxOk 8 ⟨2919, 2927, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_141 :
    b6r4c_01b_evBoxOk 8 ⟨2927, 2935, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_142 :
    b6r4c_01b_evBoxOk 8 ⟨2935, 2943, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_143 :
    b6r4c_01b_evBoxOk 8 ⟨2943, 2951, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_144 :
    b6r4c_01b_evBoxOk 8 ⟨2951, 2959, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_145 :
    b6r4c_01b_evBoxOk 8 ⟨2959, 2967, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_146 :
    b6r4c_01b_evBoxOk 8 ⟨2967, 2975, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_147 :
    b6r4c_01b_evBoxOk 8 ⟨2975, 2983, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_148 :
    b6r4c_01b_evBoxOk 8 ⟨2983, 2991, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_149 :
    b6r4c_01b_evBoxOk 8 ⟨2991, 2999, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_150 :
    b6r4c_01b_evBoxOk 8 ⟨2999, 3007, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_151 :
    b6r4c_01b_evBoxOk 8 ⟨3007, 3023, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_152 :
    b6r4c_01b_evBoxOk 8 ⟨3023, 3039, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_153 :
    b6r4c_01b_evBoxOk 8 ⟨3039, 3055, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_154 :
    b6r4c_01b_evBoxOk 8 ⟨3055, 3071, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_155 :
    b6r4c_01b_evBoxOk 8 ⟨3071, 3087, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_156 :
    b6r4c_01b_evBoxOk 8 ⟨3087, 3103, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_157 :
    b6r4c_01b_evBoxOk 8 ⟨3103, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_158 :
    b6r4c_01b_evBoxOk 8 ⟨3119, 3135, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_159 :
    b6r4c_01b_evBoxOk 8 ⟨3135, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_160 :
    b6r4c_01b_evBoxOk 8 ⟨3151, 3167, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_161 :
    b6r4c_01b_evBoxOk 8 ⟨3167, 3183, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_162 :
    b6r4c_01b_evBoxOk 8 ⟨3183, 3199, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_163 :
    b6r4c_01b_evBoxOk 8 ⟨3199, 3215, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_164 :
    b6r4c_01b_evBoxOk 8 ⟨3215, 3231, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_165 :
    b6r4c_01b_evBoxOk 8 ⟨3231, 3263, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_166 :
    b6r4c_01b_evBoxOk 8 ⟨3263, 3295, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_167 :
    b6r4c_01b_evBoxOk 8 ⟨3295, 3327, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_168 :
    b6r4c_01b_evBoxOk 8 ⟨3327, 3359, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_169 :
    b6r4c_01b_evBoxOk 8 ⟨3359, 3391, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_170 :
    b6r4c_01b_evBoxOk 8 ⟨3391, 3423, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_171 :
    b6r4c_01b_evBoxOk 8 ⟨3423, 3455, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_172 :
    b6r4c_01b_evBoxOk 8 ⟨3455, 3487, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_173 :
    b6r4c_01b_evBoxOk 8 ⟨3487, 3519, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_174 :
    b6r4c_01b_evBoxOk 8 ⟨3519, 3551, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_175 :
    b6r4c_01b_evBoxOk 8 ⟨3551, 3583, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_176 :
    b6r4c_01b_evBoxOk 8 ⟨3583, 3615, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_177 :
    b6r4c_01b_evBoxOk 8 ⟨3615, 3647, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_178 :
    b6r4c_01b_evBoxOk 8 ⟨3647, 3679, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_179 :
    b6r4c_01b_evBoxOk 8 ⟨3679, 3711, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_180 :
    b6r4c_01b_evBoxOk 8 ⟨3711, 3743, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_181 :
    b6r4c_01b_evBoxOk 8 ⟨3743, 3775, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_182 :
    b6r4c_01b_evBoxOk 8 ⟨3775, 3807, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_183 :
    b6r4c_01b_evBoxOk 8 ⟨3807, 3839, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_184 :
    b6r4c_01b_evBoxOk 8 ⟨3839, 3871, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_185 :
    b6r4c_01b_evBoxOk 8 ⟨3871, 3903, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_186 :
    b6r4c_01b_evBoxOk 8 ⟨3903, 3935, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_187 :
    b6r4c_01b_evBoxOk 8 ⟨3935, 3967, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_188 :
    b6r4c_01b_evBoxOk 8 ⟨3967, 3999, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_189 :
    b6r4c_01b_evBoxOk 8 ⟨3999, 4031, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_190 :
    b6r4c_01b_evBoxOk 8 ⟨4031, 4063, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_191 :
    b6r4c_01b_evBoxOk 8 ⟨4063, 4095, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_192 :
    b6r4c_01b_evBoxOk 8 ⟨4095, 4127, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_193 :
    b6r4c_01b_evBoxOk 8 ⟨4127, 4191, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_194 :
    b6r4c_01b_evBoxOk 8 ⟨4191, 4255, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_195 :
    b6r4c_01b_evBoxOk 8 ⟨4255, 4319, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_196 :
    b6r4c_01b_evBoxOk 8 ⟨4319, 4383, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_197 :
    b6r4c_01b_evBoxOk 8 ⟨4383, 4447, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_198 :
    b6r4c_01b_evBoxOk 8 ⟨4447, 4511, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_199 :
    b6r4c_01b_evBoxOk 8 ⟨4511, 4575, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_200 :
    b6r4c_01b_evBoxOk 8 ⟨4575, 4639, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_201 :
    b6r4c_01b_evBoxOk 8 ⟨4639, 4703, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_202 :
    b6r4c_01b_evBoxOk 8 ⟨4703, 4767, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_203 :
    b6r4c_01b_evBoxOk 8 ⟨4767, 4831, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_204 :
    b6r4c_01b_evBoxOk 8 ⟨4831, 4895, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_205 :
    b6r4c_01b_evBoxOk 8 ⟨4895, 4959, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_206 :
    b6r4c_01b_evBoxOk 8 ⟨4959, 5023, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_207 :
    b6r4c_01b_evBoxOk 8 ⟨5023, 5087, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_208 :
    b6r4c_01b_evBoxOk 8 ⟨5087, 5151, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_209 :
    b6r4c_01b_evBoxOk 8 ⟨5151, 5215, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_210 :
    b6r4c_01b_evBoxOk 8 ⟨5215, 5279, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_211 :
    b6r4c_01b_evBoxOk 8 ⟨5279, 5343, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_212 :
    b6r4c_01b_evBoxOk 8 ⟨5343, 5407, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_213 :
    b6r4c_01b_evBoxOk 8 ⟨5407, 5471, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_214 :
    b6r4c_01b_evBoxOk 8 ⟨5471, 5535, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_215 :
    b6r4c_01b_evBoxOk 8 ⟨5535, 5599, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_216 :
    b6r4c_01b_evBoxOk 8 ⟨5599, 5663, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_217 :
    b6r4c_01b_evBoxOk 8 ⟨5663, 5727, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_218 :
    b6r4c_01b_evBoxOk 8 ⟨5727, 5855, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_219 :
    b6r4c_01b_evBoxOk 8 ⟨5855, 5983, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_220 :
    b6r4c_01b_evBoxOk 8 ⟨5983, 6111, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_221 :
    b6r4c_01b_evBoxOk 8 ⟨6111, 6239, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_222 :
    b6r4c_01b_evBoxOk 8 ⟨6239, 6367, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_223 :
    b6r4c_01b_evBoxOk 8 ⟨6367, 6495, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_224 :
    b6r4c_01b_evBoxOk 8 ⟨6495, 6623, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_225 :
    b6r4c_01b_evBoxOk 8 ⟨6623, 6751, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_226 :
    b6r4c_01b_evBoxOk 8 ⟨6751, 6879, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_227 :
    b6r4c_01b_evBoxOk 8 ⟨6879, 7007, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_228 :
    b6r4c_01b_evBoxOk 8 ⟨7007, 7135, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_229 :
    b6r4c_01b_evBoxOk 8 ⟨7135, 7263, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_230 :
    b6r4c_01b_evBoxOk 8 ⟨7263, 7391, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_231 :
    b6r4c_01b_evBoxOk 8 ⟨7391, 7519, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_232 :
    b6r4c_01b_evBoxOk 8 ⟨7519, 7647, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_233 :
    b6r4c_01b_evBoxOk 8 ⟨7647, 7775, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_234 :
    b6r4c_01b_evBoxOk 8 ⟨7775, 7903, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_235 :
    b6r4c_01b_evBoxOk 8 ⟨7903, 8031, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_236 :
    b6r4c_01b_evBoxOk 8 ⟨8031, 8287, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_237 :
    b6r4c_01b_evBoxOk 8 ⟨8287, 8543, 256, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_238 :
    b6r4c_01b_evBoxOk 8 ⟨8543, 8799, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_239 :
    b6r4c_01b_evBoxOk 8 ⟨8799, 9055, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_240 :
    b6r4c_01b_evBoxOk 8 ⟨9055, 9311, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_241 :
    b6r4c_01b_evBoxOk 8 ⟨9311, 9567, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_242 :
    b6r4c_01b_evBoxOk 8 ⟨9567, 9823, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_243 :
    b6r4c_01b_evBoxOk 8 ⟨9823, 10079, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_244 :
    b6r4c_01b_evBoxOk 8 ⟨10079, 10335, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_245 :
    b6r4c_01b_evBoxOk 8 ⟨10335, 10591, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_246 :
    b6r4c_01b_evBoxOk 8 ⟨10591, 10847, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_247 :
    b6r4c_01b_evBoxOk 8 ⟨10847, 11103, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_248 :
    b6r4c_01b_evBoxOk 8 ⟨11103, 11359, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_249 :
    b6r4c_01b_evBoxOk 8 ⟨11359, 11615, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_250 :
    b6r4c_01b_evBoxOk 8 ⟨11615, 11871, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_251 :
    b6r4c_01b_evBoxOk 8 ⟨11871, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_m11 b6r4c_01b_m12 b6r4c_01b_m22
      b6r4c_01b_m11Col b6r4c_01b_m12Col b6r4c_01b_m22Col
      b6r4c_01b_hsI b6r4c_01b_hσI b6r4c_01b_heI
      8 48 1
      2541 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_m11 b6r4c_01b_m12 b6r4c_01b_m22
      b6r4c_01b_m11Col b6r4c_01b_m12Col b6r4c_01b_m22Col
      b6r4c_01b_hsI b6r4c_01b_hσI b6r4c_01b_heI
      8 48 1
      9 1 (b6r4c_01b_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_59 <|
  hr
private theorem b6r4c_01b_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_m11 b6r4c_01b_m12 b6r4c_01b_m22
      b6r4c_01b_m11Col b6r4c_01b_m12Col b6r4c_01b_m22Col
      b6r4c_01b_hsI b6r4c_01b_hσI b6r4c_01b_heI
      8 48 1
      2855 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_m11 b6r4c_01b_m12 b6r4c_01b_m22
      b6r4c_01b_m11Col b6r4c_01b_m12Col b6r4c_01b_m22Col
      b6r4c_01b_hsI b6r4c_01b_hσI b6r4c_01b_heI
      8 48 1
      2541 256 (b6r4c_01b_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_119 <|
  hr
private theorem b6r4c_01b_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_m11 b6r4c_01b_m12 b6r4c_01b_m22
      b6r4c_01b_m11Col b6r4c_01b_m12Col b6r4c_01b_m22Col
      b6r4c_01b_hsI b6r4c_01b_hσI b6r4c_01b_heI
      8 48 1
      3711 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_m11 b6r4c_01b_m12 b6r4c_01b_m22
      b6r4c_01b_m11Col b6r4c_01b_m12Col b6r4c_01b_m22Col
      b6r4c_01b_hsI b6r4c_01b_hσI b6r4c_01b_heI
      8 48 1
      2855 256 (b6r4c_01b_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_179 <|
  hr
private theorem b6r4c_01b_ev8_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_m11 b6r4c_01b_m12 b6r4c_01b_m22
      b6r4c_01b_m11Col b6r4c_01b_m12Col b6r4c_01b_m22Col
      b6r4c_01b_hsI b6r4c_01b_hσI b6r4c_01b_heI
      8 48 1
      9055 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_m11 b6r4c_01b_m12 b6r4c_01b_m22
      b6r4c_01b_m11Col b6r4c_01b_m12Col b6r4c_01b_m22Col
      b6r4c_01b_hsI b6r4c_01b_hσI b6r4c_01b_heI
      8 48 1
      3711 256 (b6r4c_01b_ev8_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_239 <|
  hr
private theorem b6r4c_01b_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_m11 b6r4c_01b_m12 b6r4c_01b_m22
      b6r4c_01b_m11Col b6r4c_01b_m12Col b6r4c_01b_m22Col
      b6r4c_01b_hsI b6r4c_01b_hσI b6r4c_01b_heI
      8 48 1
      9055 256 b6r4c_01b_ev8_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_ev8_251 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r4c_01b_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_m11 b6r4c_01b_m12 b6r4c_01b_m22
      b6r4c_01b_m11Col b6r4c_01b_m12Col b6r4c_01b_m22Col
      b6r4c_01b_hsI b6r4c_01b_hσI b6r4c_01b_heI
      8 48 1
      9 1 b6r4c_01b_ev8_boxes = true :=
  b6r4c_01b_ev8_ok_s0 <|
  b6r4c_01b_ev8_ok_s1 <|
  b6r4c_01b_ev8_ok_s2 <|
  b6r4c_01b_ev8_ok_s3 <|
  b6r4c_01b_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
