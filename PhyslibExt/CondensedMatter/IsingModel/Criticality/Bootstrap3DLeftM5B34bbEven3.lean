/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B34bbCore

/-!
# Mixed Even Chunk 3 for `[0.51125,0.512]x[1.3225,1.325]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m5b_34bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_34bb_ev6_0 :
    m5b_34bb_evBoxOk 6 ⟨1792, 1793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_1 :
    m5b_34bb_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_2 :
    m5b_34bb_evBoxOk 6 ⟨1795, 1799, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_3 :
    m5b_34bb_evBoxOk 6 ⟨1799, 1807, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_4 :
    m5b_34bb_evBoxOk 6 ⟨1807, 1815, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_5 :
    m5b_34bb_evBoxOk 6 ⟨1815, 1823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_6 :
    m5b_34bb_evBoxOk 6 ⟨1823, 1831, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_7 :
    m5b_34bb_evBoxOk 6 ⟨1831, 1839, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_8 :
    m5b_34bb_evBoxOk 6 ⟨1839, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_9 :
    m5b_34bb_evBoxOk 6 ⟨1855, 1871, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_10 :
    m5b_34bb_evBoxOk 6 ⟨1871, 1887, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_11 :
    m5b_34bb_evBoxOk 6 ⟨1887, 1903, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_12 :
    m5b_34bb_evBoxOk 6 ⟨1903, 1919, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_13 :
    m5b_34bb_evBoxOk 6 ⟨1919, 1935, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_14 :
    m5b_34bb_evBoxOk 6 ⟨1935, 1951, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_15 :
    m5b_34bb_evBoxOk 6 ⟨1951, 1967, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_16 :
    m5b_34bb_evBoxOk 6 ⟨1967, 1983, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_17 :
    m5b_34bb_evBoxOk 6 ⟨1983, 1999, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_18 :
    m5b_34bb_evBoxOk 6 ⟨1999, 2015, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_19 :
    m5b_34bb_evBoxOk 6 ⟨2015, 2031, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_20 :
    m5b_34bb_evBoxOk 6 ⟨2031, 2047, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_21 :
    m5b_34bb_evBoxOk 6 ⟨2047, 2063, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_22 :
    m5b_34bb_evBoxOk 6 ⟨2063, 2079, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_23 :
    m5b_34bb_evBoxOk 6 ⟨2079, 2095, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_24 :
    m5b_34bb_evBoxOk 6 ⟨2095, 2111, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_25 :
    m5b_34bb_evBoxOk 6 ⟨2111, 2127, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_26 :
    m5b_34bb_evBoxOk 6 ⟨2127, 2143, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_27 :
    m5b_34bb_evBoxOk 6 ⟨2143, 2159, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_28 :
    m5b_34bb_evBoxOk 6 ⟨2159, 2175, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_29 :
    m5b_34bb_evBoxOk 6 ⟨2175, 2191, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_30 :
    m5b_34bb_evBoxOk 6 ⟨2191, 2207, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_31 :
    m5b_34bb_evBoxOk 6 ⟨2207, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_32 :
    m5b_34bb_evBoxOk 6 ⟨2223, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_33 :
    m5b_34bb_evBoxOk 6 ⟨2239, 2255, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_34 :
    m5b_34bb_evBoxOk 6 ⟨2255, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_35 :
    m5b_34bb_evBoxOk 6 ⟨2263, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_36 :
    m5b_34bb_evBoxOk 6 ⟨2271, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_37 :
    m5b_34bb_evBoxOk 6 ⟨2279, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_38 :
    m5b_34bb_evBoxOk 6 ⟨2287, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_39 :
    m5b_34bb_evBoxOk 6 ⟨2295, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_40 :
    m5b_34bb_evBoxOk 6 ⟨2303, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_41 :
    m5b_34bb_evBoxOk 6 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_42 :
    m5b_34bb_evBoxOk 6 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_43 :
    m5b_34bb_evBoxOk 6 ⟨2327, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_44 :
    m5b_34bb_evBoxOk 6 ⟨2335, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_45 :
    m5b_34bb_evBoxOk 6 ⟨2343, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_46 :
    m5b_34bb_evBoxOk 6 ⟨2351, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_47 :
    m5b_34bb_evBoxOk 6 ⟨2359, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_48 :
    m5b_34bb_evBoxOk 6 ⟨2367, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_49 :
    m5b_34bb_evBoxOk 6 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_50 :
    m5b_34bb_evBoxOk 6 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_51 :
    m5b_34bb_evBoxOk 6 ⟨2391, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_52 :
    m5b_34bb_evBoxOk 6 ⟨2399, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_53 :
    m5b_34bb_evBoxOk 6 ⟨2407, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_54 :
    m5b_34bb_evBoxOk 6 ⟨2415, 2423, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_55 :
    m5b_34bb_evBoxOk 6 ⟨2423, 2431, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_56 :
    m5b_34bb_evBoxOk 6 ⟨2431, 2439, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_57 :
    m5b_34bb_evBoxOk 6 ⟨2439, 2447, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_58 :
    m5b_34bb_evBoxOk 6 ⟨2447, 2455, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_59 :
    m5b_34bb_evBoxOk 6 ⟨2455, 2463, 256, 20, 7, 2⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_60 :
    m5b_34bb_evBoxOk 6 ⟨2463, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_61 :
    m5b_34bb_evBoxOk 6 ⟨2467, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_62 :
    m5b_34bb_evBoxOk 6 ⟨2471, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_63 :
    m5b_34bb_evBoxOk 6 ⟨2475, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_64 :
    m5b_34bb_evBoxOk 6 ⟨2479, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_65 :
    m5b_34bb_evBoxOk 6 ⟨2483, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_66 :
    m5b_34bb_evBoxOk 6 ⟨2487, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_67 :
    m5b_34bb_evBoxOk 6 ⟨2491, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_68 :
    m5b_34bb_evBoxOk 6 ⟨2495, 2499, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_69 :
    m5b_34bb_evBoxOk 6 ⟨2499, 2503, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_70 :
    m5b_34bb_evBoxOk 6 ⟨2503, 2507, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_71 :
    m5b_34bb_evBoxOk 6 ⟨2507, 2511, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_72 :
    m5b_34bb_evBoxOk 6 ⟨2511, 2515, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_73 :
    m5b_34bb_evBoxOk 6 ⟨2515, 2519, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_74 :
    m5b_34bb_evBoxOk 6 ⟨2519, 2523, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_75 :
    m5b_34bb_evBoxOk 6 ⟨2523, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_76 :
    m5b_34bb_evBoxOk 6 ⟨2527, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_77 :
    m5b_34bb_evBoxOk 6 ⟨2531, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_78 :
    m5b_34bb_evBoxOk 6 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_79 :
    m5b_34bb_evBoxOk 6 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_80 :
    m5b_34bb_evBoxOk 6 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_81 :
    m5b_34bb_evBoxOk 6 ⟨2547, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_82 :
    m5b_34bb_evBoxOk 6 ⟨2551, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_83 :
    m5b_34bb_evBoxOk 6 ⟨2555, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_84 :
    m5b_34bb_evBoxOk 6 ⟨2559, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_85 :
    m5b_34bb_evBoxOk 6 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_86 :
    m5b_34bb_evBoxOk 6 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_87 :
    m5b_34bb_evBoxOk 6 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_88 :
    m5b_34bb_evBoxOk 6 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_89 :
    m5b_34bb_evBoxOk 6 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_90 :
    m5b_34bb_evBoxOk 6 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_91 :
    m5b_34bb_evBoxOk 6 ⟨2587, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_92 :
    m5b_34bb_evBoxOk 6 ⟨2591, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_93 :
    m5b_34bb_evBoxOk 6 ⟨2595, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_94 :
    m5b_34bb_evBoxOk 6 ⟨2599, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_95 :
    m5b_34bb_evBoxOk 6 ⟨2603, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_96 :
    m5b_34bb_evBoxOk 6 ⟨2607, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_97 :
    m5b_34bb_evBoxOk 6 ⟨2611, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_98 :
    m5b_34bb_evBoxOk 6 ⟨2615, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_99 :
    m5b_34bb_evBoxOk 6 ⟨2619, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_100 :
    m5b_34bb_evBoxOk 6 ⟨2623, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_101 :
    m5b_34bb_evBoxOk 6 ⟨2627, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_102 :
    m5b_34bb_evBoxOk 6 ⟨2631, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_103 :
    m5b_34bb_evBoxOk 6 ⟨2635, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_104 :
    m5b_34bb_evBoxOk 6 ⟨2639, 2647, 256, 19, 8, 2⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_105 :
    m5b_34bb_evBoxOk 6 ⟨2647, 2655, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_106 :
    m5b_34bb_evBoxOk 6 ⟨2655, 2663, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_107 :
    m5b_34bb_evBoxOk 6 ⟨2663, 2671, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_108 :
    m5b_34bb_evBoxOk 6 ⟨2671, 2679, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_109 :
    m5b_34bb_evBoxOk 6 ⟨2679, 2687, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_110 :
    m5b_34bb_evBoxOk 6 ⟨2687, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_111 :
    m5b_34bb_evBoxOk 6 ⟨2695, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_112 :
    m5b_34bb_evBoxOk 6 ⟨2703, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_113 :
    m5b_34bb_evBoxOk 6 ⟨2711, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_114 :
    m5b_34bb_evBoxOk 6 ⟨2719, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_115 :
    m5b_34bb_evBoxOk 6 ⟨2727, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_116 :
    m5b_34bb_evBoxOk 6 ⟨2735, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_117 :
    m5b_34bb_evBoxOk 6 ⟨2743, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_118 :
    m5b_34bb_evBoxOk 6 ⟨2751, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_119 :
    m5b_34bb_evBoxOk 6 ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_120 :
    m5b_34bb_evBoxOk 6 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_121 :
    m5b_34bb_evBoxOk 6 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_122 :
    m5b_34bb_evBoxOk 6 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_123 :
    m5b_34bb_evBoxOk 6 ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_124 :
    m5b_34bb_evBoxOk 6 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_125 :
    m5b_34bb_evBoxOk 6 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_126 :
    m5b_34bb_evBoxOk 6 ⟨2815, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_127 :
    m5b_34bb_evBoxOk 6 ⟨2823, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_128 :
    m5b_34bb_evBoxOk 6 ⟨2831, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_129 :
    m5b_34bb_evBoxOk 6 ⟨2839, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_130 :
    m5b_34bb_evBoxOk 6 ⟨2847, 2855, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_131 :
    m5b_34bb_evBoxOk 6 ⟨2855, 2863, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_132 :
    m5b_34bb_evBoxOk 6 ⟨2863, 2871, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_133 :
    m5b_34bb_evBoxOk 6 ⟨2871, 2879, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_134 :
    m5b_34bb_evBoxOk 6 ⟨2879, 2887, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_135 :
    m5b_34bb_evBoxOk 6 ⟨2887, 2903, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_136 :
    m5b_34bb_evBoxOk 6 ⟨2903, 2919, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_137 :
    m5b_34bb_evBoxOk 6 ⟨2919, 2935, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_138 :
    m5b_34bb_evBoxOk 6 ⟨2935, 2951, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_139 :
    m5b_34bb_evBoxOk 6 ⟨2951, 2967, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_140 :
    m5b_34bb_evBoxOk 6 ⟨2967, 2983, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_141 :
    m5b_34bb_evBoxOk 6 ⟨2983, 2999, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_142 :
    m5b_34bb_evBoxOk 6 ⟨2999, 3015, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_143 :
    m5b_34bb_evBoxOk 6 ⟨3015, 3031, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_144 :
    m5b_34bb_evBoxOk 6 ⟨3031, 3047, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_145 :
    m5b_34bb_evBoxOk 6 ⟨3047, 3063, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_146 :
    m5b_34bb_evBoxOk 6 ⟨3063, 3079, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_147 :
    m5b_34bb_evBoxOk 6 ⟨3079, 3095, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_148 :
    m5b_34bb_evBoxOk 6 ⟨3095, 3111, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_149 :
    m5b_34bb_evBoxOk 6 ⟨3111, 3127, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_150 :
    m5b_34bb_evBoxOk 6 ⟨3127, 3143, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_151 :
    m5b_34bb_evBoxOk 6 ⟨3143, 3159, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_152 :
    m5b_34bb_evBoxOk 6 ⟨3159, 3175, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_153 :
    m5b_34bb_evBoxOk 6 ⟨3175, 3191, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_154 :
    m5b_34bb_evBoxOk 6 ⟨3191, 3207, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_155 :
    m5b_34bb_evBoxOk 6 ⟨3207, 3223, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_156 :
    m5b_34bb_evBoxOk 6 ⟨3223, 3239, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_157 :
    m5b_34bb_evBoxOk 6 ⟨3239, 3271, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_158 :
    m5b_34bb_evBoxOk 6 ⟨3271, 3303, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_159 :
    m5b_34bb_evBoxOk 6 ⟨3303, 3335, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_160 :
    m5b_34bb_evBoxOk 6 ⟨3335, 3367, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_161 :
    m5b_34bb_evBoxOk 6 ⟨3367, 3399, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_162 :
    m5b_34bb_evBoxOk 6 ⟨3399, 3431, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_163 :
    m5b_34bb_evBoxOk 6 ⟨3431, 3463, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_164 :
    m5b_34bb_evBoxOk 6 ⟨3463, 3495, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_165 :
    m5b_34bb_evBoxOk 6 ⟨3495, 3527, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_166 :
    m5b_34bb_evBoxOk 6 ⟨3527, 3559, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_167 :
    m5b_34bb_evBoxOk 6 ⟨3559, 3591, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_168 :
    m5b_34bb_evBoxOk 6 ⟨3591, 3623, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_169 :
    m5b_34bb_evBoxOk 6 ⟨3623, 3655, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_170 :
    m5b_34bb_evBoxOk 6 ⟨3655, 3687, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_171 :
    m5b_34bb_evBoxOk 6 ⟨3687, 3719, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_172 :
    m5b_34bb_evBoxOk 6 ⟨3719, 3751, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_173 :
    m5b_34bb_evBoxOk 6 ⟨3751, 3783, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_174 :
    m5b_34bb_evBoxOk 6 ⟨3783, 3815, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_175 :
    m5b_34bb_evBoxOk 6 ⟨3815, 3847, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_176 :
    m5b_34bb_evBoxOk 6 ⟨3847, 3911, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_177 :
    m5b_34bb_evBoxOk 6 ⟨3911, 3975, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_178 :
    m5b_34bb_evBoxOk 6 ⟨3975, 4039, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_179 :
    m5b_34bb_evBoxOk 6 ⟨4039, 4103, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_180 :
    m5b_34bb_evBoxOk 6 ⟨4103, 4167, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_181 :
    m5b_34bb_evBoxOk 6 ⟨4167, 4231, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_182 :
    m5b_34bb_evBoxOk 6 ⟨4231, 4295, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_183 :
    m5b_34bb_evBoxOk 6 ⟨4295, 4359, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_184 :
    m5b_34bb_evBoxOk 6 ⟨4359, 4423, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_185 :
    m5b_34bb_evBoxOk 6 ⟨4423, 4487, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_186 :
    m5b_34bb_evBoxOk 6 ⟨4487, 4551, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_187 :
    m5b_34bb_evBoxOk 6 ⟨4551, 4615, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_188 :
    m5b_34bb_evBoxOk 6 ⟨4615, 4679, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_189 :
    m5b_34bb_evBoxOk 6 ⟨4679, 4743, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_190 :
    m5b_34bb_evBoxOk 6 ⟨4743, 4807, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_191 :
    m5b_34bb_evBoxOk 6 ⟨4807, 4871, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_192 :
    m5b_34bb_evBoxOk 6 ⟨4871, 4935, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_193 :
    m5b_34bb_evBoxOk 6 ⟨4935, 5063, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_194 :
    m5b_34bb_evBoxOk 6 ⟨5063, 5191, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_195 :
    m5b_34bb_evBoxOk 6 ⟨5191, 5319, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_196 :
    m5b_34bb_evBoxOk 6 ⟨5319, 5447, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_197 :
    m5b_34bb_evBoxOk 6 ⟨5447, 5575, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_198 :
    m5b_34bb_evBoxOk 6 ⟨5575, 5703, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_199 :
    m5b_34bb_evBoxOk 6 ⟨5703, 5831, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_200 :
    m5b_34bb_evBoxOk 6 ⟨5831, 5959, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_201 :
    m5b_34bb_evBoxOk 6 ⟨5959, 6087, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_202 :
    m5b_34bb_evBoxOk 6 ⟨6087, 6215, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_203 :
    m5b_34bb_evBoxOk 6 ⟨6215, 6343, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_204 :
    m5b_34bb_evBoxOk 6 ⟨6343, 6471, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_205 :
    m5b_34bb_evBoxOk 6 ⟨6471, 6599, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_206 :
    m5b_34bb_evBoxOk 6 ⟨6599, 6727, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_207 :
    m5b_34bb_evBoxOk 6 ⟨6727, 6855, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_208 :
    m5b_34bb_evBoxOk 6 ⟨6855, 6983, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_209 :
    m5b_34bb_evBoxOk 6 ⟨6983, 7111, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_210 :
    m5b_34bb_evBoxOk 6 ⟨7111, 7239, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_211 :
    m5b_34bb_evBoxOk 6 ⟨7239, 7495, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_212 :
    m5b_34bb_evBoxOk 6 ⟨7495, 7751, 256, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_213 :
    m5b_34bb_evBoxOk 6 ⟨7751, 8007, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_214 :
    m5b_34bb_evBoxOk 6 ⟨8007, 8263, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_215 :
    m5b_34bb_evBoxOk 6 ⟨8263, 8519, 256, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_216 :
    m5b_34bb_evBoxOk 6 ⟨8519, 8775, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_217 :
    m5b_34bb_evBoxOk 6 ⟨8775, 9031, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_218 :
    m5b_34bb_evBoxOk 6 ⟨9031, 9287, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_219 :
    m5b_34bb_evBoxOk 6 ⟨9287, 9543, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_220 :
    m5b_34bb_evBoxOk 6 ⟨9543, 9799, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_221 :
    m5b_34bb_evBoxOk 6 ⟨9799, 10055, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_222 :
    m5b_34bb_evBoxOk 6 ⟨10055, 10311, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_223 :
    m5b_34bb_evBoxOk 6 ⟨10311, 10567, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_224 :
    m5b_34bb_evBoxOk 6 ⟨10567, 10823, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_225 :
    m5b_34bb_evBoxOk 6 ⟨10823, 11079, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_226 :
    m5b_34bb_evBoxOk 6 ⟨11079, 11335, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_227 :
    m5b_34bb_evBoxOk 6 ⟨11335, 11591, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_228 :
    m5b_34bb_evBoxOk 6 ⟨11591, 11847, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_229 :
    m5b_34bb_evBoxOk 6 ⟨11847, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_34bb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34bb_m11 m5b_34bb_m12 m5b_34bb_m22
      m5b_34bb_m11Col m5b_34bb_m12Col m5b_34bb_m22Col
      m5b_34bb_hsI m5b_34bb_hσI m5b_34bb_heI
      6 48 1
      2463 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34bb_m11 m5b_34bb_m12 m5b_34bb_m22
      m5b_34bb_m11Col m5b_34bb_m12Col m5b_34bb_m22Col
      m5b_34bb_hsI m5b_34bb_hσI m5b_34bb_heI
      6 48 1
      7 1 (m5b_34bb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_59 <|
  hr
private theorem m5b_34bb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34bb_m11 m5b_34bb_m12 m5b_34bb_m22
      m5b_34bb_m11Col m5b_34bb_m12Col m5b_34bb_m22Col
      m5b_34bb_hsI m5b_34bb_hσI m5b_34bb_heI
      6 48 1
      2767 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34bb_m11 m5b_34bb_m12 m5b_34bb_m22
      m5b_34bb_m11Col m5b_34bb_m12Col m5b_34bb_m22Col
      m5b_34bb_hsI m5b_34bb_hσI m5b_34bb_heI
      6 48 1
      2463 256 (m5b_34bb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_119 <|
  hr
private theorem m5b_34bb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34bb_m11 m5b_34bb_m12 m5b_34bb_m22
      m5b_34bb_m11Col m5b_34bb_m12Col m5b_34bb_m22Col
      m5b_34bb_hsI m5b_34bb_hσI m5b_34bb_heI
      6 48 1
      4103 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34bb_m11 m5b_34bb_m12 m5b_34bb_m22
      m5b_34bb_m11Col m5b_34bb_m12Col m5b_34bb_m22Col
      m5b_34bb_hsI m5b_34bb_hσI m5b_34bb_heI
      6 48 1
      2767 256 (m5b_34bb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_179 <|
  hr
private theorem m5b_34bb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34bb_m11 m5b_34bb_m12 m5b_34bb_m22
      m5b_34bb_m11Col m5b_34bb_m12Col m5b_34bb_m22Col
      m5b_34bb_hsI m5b_34bb_hσI m5b_34bb_heI
      6 48 1
      4103 256 m5b_34bb_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_ev6_229 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5b_34bb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34bb_m11 m5b_34bb_m12 m5b_34bb_m22
      m5b_34bb_m11Col m5b_34bb_m12Col m5b_34bb_m22Col
      m5b_34bb_hsI m5b_34bb_hσI m5b_34bb_heI
      6 48 1
      7 1 m5b_34bb_ev6_boxes = true :=
  m5b_34bb_ev6_ok_s0 <|
  m5b_34bb_ev6_ok_s1 <|
  m5b_34bb_ev6_ok_s2 <|
  m5b_34bb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
