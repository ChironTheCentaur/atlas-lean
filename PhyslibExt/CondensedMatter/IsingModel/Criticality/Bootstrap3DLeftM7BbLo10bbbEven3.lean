/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo10bbbCore

/-!
# Mixed Even Chunk 3 for `[0.51425,0.515]x[1.352812,1.35375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7bblo_10bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_10bbb_ev6_0 :
    m7bblo_10bbb_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_1 :
    m7bblo_10bbb_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_2 :
    m7bblo_10bbb_evBoxOk 6 ⟨1795, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_3 :
    m7bblo_10bbb_evBoxOk 6 ⟨1799, 1803, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_4 :
    m7bblo_10bbb_evBoxOk 6 ⟨1803, 1807, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_5 :
    m7bblo_10bbb_evBoxOk 6 ⟨1807, 1815, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_6 :
    m7bblo_10bbb_evBoxOk 6 ⟨1815, 1823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_7 :
    m7bblo_10bbb_evBoxOk 6 ⟨1823, 1831, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_8 :
    m7bblo_10bbb_evBoxOk 6 ⟨1831, 1839, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_9 :
    m7bblo_10bbb_evBoxOk 6 ⟨1839, 1847, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_10 :
    m7bblo_10bbb_evBoxOk 6 ⟨1847, 1855, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_11 :
    m7bblo_10bbb_evBoxOk 6 ⟨1855, 1863, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_12 :
    m7bblo_10bbb_evBoxOk 6 ⟨1863, 1879, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_13 :
    m7bblo_10bbb_evBoxOk 6 ⟨1879, 1895, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_14 :
    m7bblo_10bbb_evBoxOk 6 ⟨1895, 1911, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_15 :
    m7bblo_10bbb_evBoxOk 6 ⟨1911, 1927, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_16 :
    m7bblo_10bbb_evBoxOk 6 ⟨1927, 1943, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_17 :
    m7bblo_10bbb_evBoxOk 6 ⟨1943, 1959, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_18 :
    m7bblo_10bbb_evBoxOk 6 ⟨1959, 1975, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_19 :
    m7bblo_10bbb_evBoxOk 6 ⟨1975, 1991, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_20 :
    m7bblo_10bbb_evBoxOk 6 ⟨1991, 2007, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_21 :
    m7bblo_10bbb_evBoxOk 6 ⟨2007, 2023, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_22 :
    m7bblo_10bbb_evBoxOk 6 ⟨2023, 2039, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_23 :
    m7bblo_10bbb_evBoxOk 6 ⟨2039, 2055, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_24 :
    m7bblo_10bbb_evBoxOk 6 ⟨2055, 2071, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_25 :
    m7bblo_10bbb_evBoxOk 6 ⟨2071, 2087, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_26 :
    m7bblo_10bbb_evBoxOk 6 ⟨2087, 2103, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_27 :
    m7bblo_10bbb_evBoxOk 6 ⟨2103, 2119, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_28 :
    m7bblo_10bbb_evBoxOk 6 ⟨2119, 2135, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_29 :
    m7bblo_10bbb_evBoxOk 6 ⟨2135, 2151, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_30 :
    m7bblo_10bbb_evBoxOk 6 ⟨2151, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_31 :
    m7bblo_10bbb_evBoxOk 6 ⟨2167, 2183, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_32 :
    m7bblo_10bbb_evBoxOk 6 ⟨2183, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_33 :
    m7bblo_10bbb_evBoxOk 6 ⟨2199, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_34 :
    m7bblo_10bbb_evBoxOk 6 ⟨2215, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_35 :
    m7bblo_10bbb_evBoxOk 6 ⟨2231, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_36 :
    m7bblo_10bbb_evBoxOk 6 ⟨2247, 2263, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_37 :
    m7bblo_10bbb_evBoxOk 6 ⟨2263, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_38 :
    m7bblo_10bbb_evBoxOk 6 ⟨2271, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_39 :
    m7bblo_10bbb_evBoxOk 6 ⟨2279, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_40 :
    m7bblo_10bbb_evBoxOk 6 ⟨2287, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_41 :
    m7bblo_10bbb_evBoxOk 6 ⟨2295, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_42 :
    m7bblo_10bbb_evBoxOk 6 ⟨2303, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_43 :
    m7bblo_10bbb_evBoxOk 6 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_44 :
    m7bblo_10bbb_evBoxOk 6 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_45 :
    m7bblo_10bbb_evBoxOk 6 ⟨2327, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_46 :
    m7bblo_10bbb_evBoxOk 6 ⟨2335, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_47 :
    m7bblo_10bbb_evBoxOk 6 ⟨2343, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_48 :
    m7bblo_10bbb_evBoxOk 6 ⟨2351, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_49 :
    m7bblo_10bbb_evBoxOk 6 ⟨2359, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_50 :
    m7bblo_10bbb_evBoxOk 6 ⟨2367, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_51 :
    m7bblo_10bbb_evBoxOk 6 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_52 :
    m7bblo_10bbb_evBoxOk 6 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_53 :
    m7bblo_10bbb_evBoxOk 6 ⟨2391, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_54 :
    m7bblo_10bbb_evBoxOk 6 ⟨2399, 2407, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_55 :
    m7bblo_10bbb_evBoxOk 6 ⟨2407, 2415, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_56 :
    m7bblo_10bbb_evBoxOk 6 ⟨2415, 2423, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_57 :
    m7bblo_10bbb_evBoxOk 6 ⟨2423, 2427, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_58 :
    m7bblo_10bbb_evBoxOk 6 ⟨2427, 2431, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_59 :
    m7bblo_10bbb_evBoxOk 6 ⟨2431, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_60 :
    m7bblo_10bbb_evBoxOk 6 ⟨2435, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_61 :
    m7bblo_10bbb_evBoxOk 6 ⟨2439, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_62 :
    m7bblo_10bbb_evBoxOk 6 ⟨2443, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_63 :
    m7bblo_10bbb_evBoxOk 6 ⟨2447, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_64 :
    m7bblo_10bbb_evBoxOk 6 ⟨2451, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_65 :
    m7bblo_10bbb_evBoxOk 6 ⟨2455, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_66 :
    m7bblo_10bbb_evBoxOk 6 ⟨2459, 2463, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_67 :
    m7bblo_10bbb_evBoxOk 6 ⟨2463, 2467, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_68 :
    m7bblo_10bbb_evBoxOk 6 ⟨2467, 2471, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_69 :
    m7bblo_10bbb_evBoxOk 6 ⟨2471, 2475, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_70 :
    m7bblo_10bbb_evBoxOk 6 ⟨2475, 2479, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_71 :
    m7bblo_10bbb_evBoxOk 6 ⟨2479, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_72 :
    m7bblo_10bbb_evBoxOk 6 ⟨2483, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_73 :
    m7bblo_10bbb_evBoxOk 6 ⟨2487, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_74 :
    m7bblo_10bbb_evBoxOk 6 ⟨2491, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_75 :
    m7bblo_10bbb_evBoxOk 6 ⟨2495, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_76 :
    m7bblo_10bbb_evBoxOk 6 ⟨2499, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_77 :
    m7bblo_10bbb_evBoxOk 6 ⟨2503, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_78 :
    m7bblo_10bbb_evBoxOk 6 ⟨2507, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_79 :
    m7bblo_10bbb_evBoxOk 6 ⟨2511, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_80 :
    m7bblo_10bbb_evBoxOk 6 ⟨2515, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_81 :
    m7bblo_10bbb_evBoxOk 6 ⟨2519, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_82 :
    m7bblo_10bbb_evBoxOk 6 ⟨2523, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_83 :
    m7bblo_10bbb_evBoxOk 6 ⟨2527, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_84 :
    m7bblo_10bbb_evBoxOk 6 ⟨2531, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_85 :
    m7bblo_10bbb_evBoxOk 6 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_86 :
    m7bblo_10bbb_evBoxOk 6 ⟨2539, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_87 :
    m7bblo_10bbb_evBoxOk 6 ⟨2543, 2547, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_88 :
    m7bblo_10bbb_evBoxOk 6 ⟨2547, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_89 :
    m7bblo_10bbb_evBoxOk 6 ⟨2551, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_90 :
    m7bblo_10bbb_evBoxOk 6 ⟨2555, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_91 :
    m7bblo_10bbb_evBoxOk 6 ⟨2559, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_92 :
    m7bblo_10bbb_evBoxOk 6 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_93 :
    m7bblo_10bbb_evBoxOk 6 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_94 :
    m7bblo_10bbb_evBoxOk 6 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_95 :
    m7bblo_10bbb_evBoxOk 6 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_96 :
    m7bblo_10bbb_evBoxOk 6 ⟨2579, 2587, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_97 :
    m7bblo_10bbb_evBoxOk 6 ⟨2587, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_98 :
    m7bblo_10bbb_evBoxOk 6 ⟨2595, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_99 :
    m7bblo_10bbb_evBoxOk 6 ⟨2603, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_100 :
    m7bblo_10bbb_evBoxOk 6 ⟨2611, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_101 :
    m7bblo_10bbb_evBoxOk 6 ⟨2619, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_102 :
    m7bblo_10bbb_evBoxOk 6 ⟨2627, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_103 :
    m7bblo_10bbb_evBoxOk 6 ⟨2635, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_104 :
    m7bblo_10bbb_evBoxOk 6 ⟨2643, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_105 :
    m7bblo_10bbb_evBoxOk 6 ⟨2651, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_106 :
    m7bblo_10bbb_evBoxOk 6 ⟨2659, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_107 :
    m7bblo_10bbb_evBoxOk 6 ⟨2667, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_108 :
    m7bblo_10bbb_evBoxOk 6 ⟨2675, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_109 :
    m7bblo_10bbb_evBoxOk 6 ⟨2683, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_110 :
    m7bblo_10bbb_evBoxOk 6 ⟨2691, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_111 :
    m7bblo_10bbb_evBoxOk 6 ⟨2699, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_112 :
    m7bblo_10bbb_evBoxOk 6 ⟨2707, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_113 :
    m7bblo_10bbb_evBoxOk 6 ⟨2715, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_114 :
    m7bblo_10bbb_evBoxOk 6 ⟨2723, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_115 :
    m7bblo_10bbb_evBoxOk 6 ⟨2731, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_116 :
    m7bblo_10bbb_evBoxOk 6 ⟨2739, 2747, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_117 :
    m7bblo_10bbb_evBoxOk 6 ⟨2747, 2755, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_118 :
    m7bblo_10bbb_evBoxOk 6 ⟨2755, 2763, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_119 :
    m7bblo_10bbb_evBoxOk 6 ⟨2763, 2779, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_120 :
    m7bblo_10bbb_evBoxOk 6 ⟨2779, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_121 :
    m7bblo_10bbb_evBoxOk 6 ⟨2795, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_122 :
    m7bblo_10bbb_evBoxOk 6 ⟨2811, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_123 :
    m7bblo_10bbb_evBoxOk 6 ⟨2827, 2843, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_124 :
    m7bblo_10bbb_evBoxOk 6 ⟨2843, 2859, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_125 :
    m7bblo_10bbb_evBoxOk 6 ⟨2859, 2875, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_126 :
    m7bblo_10bbb_evBoxOk 6 ⟨2875, 2891, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_127 :
    m7bblo_10bbb_evBoxOk 6 ⟨2891, 2907, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_128 :
    m7bblo_10bbb_evBoxOk 6 ⟨2907, 2923, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_129 :
    m7bblo_10bbb_evBoxOk 6 ⟨2923, 2939, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_130 :
    m7bblo_10bbb_evBoxOk 6 ⟨2939, 2955, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_131 :
    m7bblo_10bbb_evBoxOk 6 ⟨2955, 2971, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_132 :
    m7bblo_10bbb_evBoxOk 6 ⟨2971, 2987, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_133 :
    m7bblo_10bbb_evBoxOk 6 ⟨2987, 3003, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_134 :
    m7bblo_10bbb_evBoxOk 6 ⟨3003, 3019, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_135 :
    m7bblo_10bbb_evBoxOk 6 ⟨3019, 3035, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_136 :
    m7bblo_10bbb_evBoxOk 6 ⟨3035, 3051, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_137 :
    m7bblo_10bbb_evBoxOk 6 ⟨3051, 3067, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_138 :
    m7bblo_10bbb_evBoxOk 6 ⟨3067, 3083, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_139 :
    m7bblo_10bbb_evBoxOk 6 ⟨3083, 3099, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_140 :
    m7bblo_10bbb_evBoxOk 6 ⟨3099, 3115, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_141 :
    m7bblo_10bbb_evBoxOk 6 ⟨3115, 3131, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_142 :
    m7bblo_10bbb_evBoxOk 6 ⟨3131, 3147, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_143 :
    m7bblo_10bbb_evBoxOk 6 ⟨3147, 3163, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_144 :
    m7bblo_10bbb_evBoxOk 6 ⟨3163, 3179, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_145 :
    m7bblo_10bbb_evBoxOk 6 ⟨3179, 3195, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_146 :
    m7bblo_10bbb_evBoxOk 6 ⟨3195, 3211, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_147 :
    m7bblo_10bbb_evBoxOk 6 ⟨3211, 3227, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_148 :
    m7bblo_10bbb_evBoxOk 6 ⟨3227, 3243, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_149 :
    m7bblo_10bbb_evBoxOk 6 ⟨3243, 3275, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_150 :
    m7bblo_10bbb_evBoxOk 6 ⟨3275, 3307, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_151 :
    m7bblo_10bbb_evBoxOk 6 ⟨3307, 3339, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_152 :
    m7bblo_10bbb_evBoxOk 6 ⟨3339, 3371, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_153 :
    m7bblo_10bbb_evBoxOk 6 ⟨3371, 3403, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_154 :
    m7bblo_10bbb_evBoxOk 6 ⟨3403, 3435, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_155 :
    m7bblo_10bbb_evBoxOk 6 ⟨3435, 3467, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_156 :
    m7bblo_10bbb_evBoxOk 6 ⟨3467, 3499, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_157 :
    m7bblo_10bbb_evBoxOk 6 ⟨3499, 3531, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_158 :
    m7bblo_10bbb_evBoxOk 6 ⟨3531, 3563, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_159 :
    m7bblo_10bbb_evBoxOk 6 ⟨3563, 3595, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_160 :
    m7bblo_10bbb_evBoxOk 6 ⟨3595, 3627, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_161 :
    m7bblo_10bbb_evBoxOk 6 ⟨3627, 3659, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_162 :
    m7bblo_10bbb_evBoxOk 6 ⟨3659, 3691, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_163 :
    m7bblo_10bbb_evBoxOk 6 ⟨3691, 3723, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_164 :
    m7bblo_10bbb_evBoxOk 6 ⟨3723, 3755, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_165 :
    m7bblo_10bbb_evBoxOk 6 ⟨3755, 3787, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_166 :
    m7bblo_10bbb_evBoxOk 6 ⟨3787, 3819, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_167 :
    m7bblo_10bbb_evBoxOk 6 ⟨3819, 3851, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_168 :
    m7bblo_10bbb_evBoxOk 6 ⟨3851, 3883, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_169 :
    m7bblo_10bbb_evBoxOk 6 ⟨3883, 3915, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_170 :
    m7bblo_10bbb_evBoxOk 6 ⟨3915, 3947, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_171 :
    m7bblo_10bbb_evBoxOk 6 ⟨3947, 4011, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_172 :
    m7bblo_10bbb_evBoxOk 6 ⟨4011, 4075, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_173 :
    m7bblo_10bbb_evBoxOk 6 ⟨4075, 4139, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_174 :
    m7bblo_10bbb_evBoxOk 6 ⟨4139, 4203, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_175 :
    m7bblo_10bbb_evBoxOk 6 ⟨4203, 4267, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_176 :
    m7bblo_10bbb_evBoxOk 6 ⟨4267, 4331, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_177 :
    m7bblo_10bbb_evBoxOk 6 ⟨4331, 4395, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_178 :
    m7bblo_10bbb_evBoxOk 6 ⟨4395, 4459, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_179 :
    m7bblo_10bbb_evBoxOk 6 ⟨4459, 4523, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_180 :
    m7bblo_10bbb_evBoxOk 6 ⟨4523, 4587, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_181 :
    m7bblo_10bbb_evBoxOk 6 ⟨4587, 4651, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_182 :
    m7bblo_10bbb_evBoxOk 6 ⟨4651, 4715, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_183 :
    m7bblo_10bbb_evBoxOk 6 ⟨4715, 4779, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_184 :
    m7bblo_10bbb_evBoxOk 6 ⟨4779, 4843, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_185 :
    m7bblo_10bbb_evBoxOk 6 ⟨4843, 4907, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_186 :
    m7bblo_10bbb_evBoxOk 6 ⟨4907, 4971, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_187 :
    m7bblo_10bbb_evBoxOk 6 ⟨4971, 5035, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_188 :
    m7bblo_10bbb_evBoxOk 6 ⟨5035, 5099, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_189 :
    m7bblo_10bbb_evBoxOk 6 ⟨5099, 5227, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_190 :
    m7bblo_10bbb_evBoxOk 6 ⟨5227, 5355, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_191 :
    m7bblo_10bbb_evBoxOk 6 ⟨5355, 5483, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_192 :
    m7bblo_10bbb_evBoxOk 6 ⟨5483, 5611, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_193 :
    m7bblo_10bbb_evBoxOk 6 ⟨5611, 5739, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_194 :
    m7bblo_10bbb_evBoxOk 6 ⟨5739, 5867, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_195 :
    m7bblo_10bbb_evBoxOk 6 ⟨5867, 5995, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_196 :
    m7bblo_10bbb_evBoxOk 6 ⟨5995, 6123, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_197 :
    m7bblo_10bbb_evBoxOk 6 ⟨6123, 6251, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_198 :
    m7bblo_10bbb_evBoxOk 6 ⟨6251, 6379, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_199 :
    m7bblo_10bbb_evBoxOk 6 ⟨6379, 6507, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_200 :
    m7bblo_10bbb_evBoxOk 6 ⟨6507, 6635, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_201 :
    m7bblo_10bbb_evBoxOk 6 ⟨6635, 6763, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_202 :
    m7bblo_10bbb_evBoxOk 6 ⟨6763, 6891, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_203 :
    m7bblo_10bbb_evBoxOk 6 ⟨6891, 7019, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_204 :
    m7bblo_10bbb_evBoxOk 6 ⟨7019, 7147, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_205 :
    m7bblo_10bbb_evBoxOk 6 ⟨7147, 7275, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_206 :
    m7bblo_10bbb_evBoxOk 6 ⟨7275, 7531, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_207 :
    m7bblo_10bbb_evBoxOk 6 ⟨7531, 7787, 256, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_208 :
    m7bblo_10bbb_evBoxOk 6 ⟨7787, 8043, 256, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_209 :
    m7bblo_10bbb_evBoxOk 6 ⟨8043, 8299, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_210 :
    m7bblo_10bbb_evBoxOk 6 ⟨8299, 8555, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_211 :
    m7bblo_10bbb_evBoxOk 6 ⟨8555, 8811, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_212 :
    m7bblo_10bbb_evBoxOk 6 ⟨8811, 9067, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_213 :
    m7bblo_10bbb_evBoxOk 6 ⟨9067, 9323, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_214 :
    m7bblo_10bbb_evBoxOk 6 ⟨9323, 9579, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_215 :
    m7bblo_10bbb_evBoxOk 6 ⟨9579, 9835, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_216 :
    m7bblo_10bbb_evBoxOk 6 ⟨9835, 10091, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_217 :
    m7bblo_10bbb_evBoxOk 6 ⟨10091, 10347, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_218 :
    m7bblo_10bbb_evBoxOk 6 ⟨10347, 10603, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_219 :
    m7bblo_10bbb_evBoxOk 6 ⟨10603, 10859, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_220 :
    m7bblo_10bbb_evBoxOk 6 ⟨10859, 11115, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_221 :
    m7bblo_10bbb_evBoxOk 6 ⟨11115, 11371, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_222 :
    m7bblo_10bbb_evBoxOk 6 ⟨11371, 11627, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_223 :
    m7bblo_10bbb_evBoxOk 6 ⟨11627, 11883, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_224 :
    m7bblo_10bbb_evBoxOk 6 ⟨11883, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10bbb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bbb_m11 m7bblo_10bbb_m12 m7bblo_10bbb_m22
      m7bblo_10bbb_m11Col m7bblo_10bbb_m12Col m7bblo_10bbb_m22Col
      m7bblo_10bbb_hsI m7bblo_10bbb_hσI m7bblo_10bbb_heI
      6 48 1
      2435 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bbb_m11 m7bblo_10bbb_m12 m7bblo_10bbb_m22
      m7bblo_10bbb_m11Col m7bblo_10bbb_m12Col m7bblo_10bbb_m22Col
      m7bblo_10bbb_hsI m7bblo_10bbb_hσI m7bblo_10bbb_heI
      6 48 1
      7 1 (m7bblo_10bbb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_59 <|
  hr
private theorem m7bblo_10bbb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bbb_m11 m7bblo_10bbb_m12 m7bblo_10bbb_m22
      m7bblo_10bbb_m11Col m7bblo_10bbb_m12Col m7bblo_10bbb_m22Col
      m7bblo_10bbb_hsI m7bblo_10bbb_hσI m7bblo_10bbb_heI
      6 48 1
      2779 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bbb_m11 m7bblo_10bbb_m12 m7bblo_10bbb_m22
      m7bblo_10bbb_m11Col m7bblo_10bbb_m12Col m7bblo_10bbb_m22Col
      m7bblo_10bbb_hsI m7bblo_10bbb_hσI m7bblo_10bbb_heI
      6 48 1
      2435 256 (m7bblo_10bbb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_119 <|
  hr
private theorem m7bblo_10bbb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bbb_m11 m7bblo_10bbb_m12 m7bblo_10bbb_m22
      m7bblo_10bbb_m11Col m7bblo_10bbb_m12Col m7bblo_10bbb_m22Col
      m7bblo_10bbb_hsI m7bblo_10bbb_hσI m7bblo_10bbb_heI
      6 48 1
      4523 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bbb_m11 m7bblo_10bbb_m12 m7bblo_10bbb_m22
      m7bblo_10bbb_m11Col m7bblo_10bbb_m12Col m7bblo_10bbb_m22Col
      m7bblo_10bbb_hsI m7bblo_10bbb_hσI m7bblo_10bbb_heI
      6 48 1
      2779 256 (m7bblo_10bbb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_179 <|
  hr
private theorem m7bblo_10bbb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bbb_m11 m7bblo_10bbb_m12 m7bblo_10bbb_m22
      m7bblo_10bbb_m11Col m7bblo_10bbb_m12Col m7bblo_10bbb_m22Col
      m7bblo_10bbb_hsI m7bblo_10bbb_hσI m7bblo_10bbb_heI
      6 48 1
      4523 256 m7bblo_10bbb_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bbb_ev6_224 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bblo_10bbb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bbb_m11 m7bblo_10bbb_m12 m7bblo_10bbb_m22
      m7bblo_10bbb_m11Col m7bblo_10bbb_m12Col m7bblo_10bbb_m22Col
      m7bblo_10bbb_hsI m7bblo_10bbb_hσI m7bblo_10bbb_heI
      6 48 1
      7 1 m7bblo_10bbb_ev6_boxes = true :=
  m7bblo_10bbb_ev6_ok_s0 <|
  m7bblo_10bbb_ev6_ok_s1 <|
  m7bblo_10bbb_ev6_ok_s2 <|
  m7bblo_10bbb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
