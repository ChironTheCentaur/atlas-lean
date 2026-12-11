/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500baCore

/-!
# Mixed Even Chunk 3 for `[0.5177,0.51805]x[1.382792,1.3835]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b5art5_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00ba_ev6_0 :
    b5art5_00ba_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_1 :
    b5art5_00ba_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_2 :
    b5art5_00ba_evBoxOk 6 ⟨1795, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_3 :
    b5art5_00ba_evBoxOk 6 ⟨1799, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_4 :
    b5art5_00ba_evBoxOk 6 ⟨1803, 1807, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_5 :
    b5art5_00ba_evBoxOk 6 ⟨1807, 1811, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_6 :
    b5art5_00ba_evBoxOk 6 ⟨1811, 1815, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_7 :
    b5art5_00ba_evBoxOk 6 ⟨1815, 1819, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_8 :
    b5art5_00ba_evBoxOk 6 ⟨1819, 1823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_9 :
    b5art5_00ba_evBoxOk 6 ⟨1823, 1831, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_10 :
    b5art5_00ba_evBoxOk 6 ⟨1831, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_11 :
    b5art5_00ba_evBoxOk 6 ⟨1839, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_12 :
    b5art5_00ba_evBoxOk 6 ⟨1847, 1855, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_13 :
    b5art5_00ba_evBoxOk 6 ⟨1855, 1863, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_14 :
    b5art5_00ba_evBoxOk 6 ⟨1863, 1871, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_15 :
    b5art5_00ba_evBoxOk 6 ⟨1871, 1879, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_16 :
    b5art5_00ba_evBoxOk 6 ⟨1879, 1887, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_17 :
    b5art5_00ba_evBoxOk 6 ⟨1887, 1895, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_18 :
    b5art5_00ba_evBoxOk 6 ⟨1895, 1903, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_19 :
    b5art5_00ba_evBoxOk 6 ⟨1903, 1911, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_20 :
    b5art5_00ba_evBoxOk 6 ⟨1911, 1919, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_21 :
    b5art5_00ba_evBoxOk 6 ⟨1919, 1927, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_22 :
    b5art5_00ba_evBoxOk 6 ⟨1927, 1935, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_23 :
    b5art5_00ba_evBoxOk 6 ⟨1935, 1943, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_24 :
    b5art5_00ba_evBoxOk 6 ⟨1943, 1951, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_25 :
    b5art5_00ba_evBoxOk 6 ⟨1951, 1959, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_26 :
    b5art5_00ba_evBoxOk 6 ⟨1959, 1967, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_27 :
    b5art5_00ba_evBoxOk 6 ⟨1967, 1975, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_28 :
    b5art5_00ba_evBoxOk 6 ⟨1975, 1983, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_29 :
    b5art5_00ba_evBoxOk 6 ⟨1983, 1991, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_30 :
    b5art5_00ba_evBoxOk 6 ⟨1991, 1999, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_31 :
    b5art5_00ba_evBoxOk 6 ⟨1999, 2007, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_32 :
    b5art5_00ba_evBoxOk 6 ⟨2007, 2015, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_33 :
    b5art5_00ba_evBoxOk 6 ⟨2015, 2023, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_34 :
    b5art5_00ba_evBoxOk 6 ⟨2023, 2031, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_35 :
    b5art5_00ba_evBoxOk 6 ⟨2031, 2039, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_36 :
    b5art5_00ba_evBoxOk 6 ⟨2039, 2047, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_37 :
    b5art5_00ba_evBoxOk 6 ⟨2047, 2055, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_38 :
    b5art5_00ba_evBoxOk 6 ⟨2055, 2063, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_39 :
    b5art5_00ba_evBoxOk 6 ⟨2063, 2071, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_40 :
    b5art5_00ba_evBoxOk 6 ⟨2071, 2079, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_41 :
    b5art5_00ba_evBoxOk 6 ⟨2079, 2087, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_42 :
    b5art5_00ba_evBoxOk 6 ⟨2087, 2095, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_43 :
    b5art5_00ba_evBoxOk 6 ⟨2095, 2103, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_44 :
    b5art5_00ba_evBoxOk 6 ⟨2103, 2111, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_45 :
    b5art5_00ba_evBoxOk 6 ⟨2111, 2119, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_46 :
    b5art5_00ba_evBoxOk 6 ⟨2119, 2127, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_47 :
    b5art5_00ba_evBoxOk 6 ⟨2127, 2135, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_48 :
    b5art5_00ba_evBoxOk 6 ⟨2135, 2143, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_49 :
    b5art5_00ba_evBoxOk 6 ⟨2143, 2151, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_50 :
    b5art5_00ba_evBoxOk 6 ⟨2151, 2159, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_51 :
    b5art5_00ba_evBoxOk 6 ⟨2159, 2167, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_52 :
    b5art5_00ba_evBoxOk 6 ⟨2167, 2175, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_53 :
    b5art5_00ba_evBoxOk 6 ⟨2175, 2183, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_54 :
    b5art5_00ba_evBoxOk 6 ⟨2183, 2191, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_55 :
    b5art5_00ba_evBoxOk 6 ⟨2191, 2199, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_56 :
    b5art5_00ba_evBoxOk 6 ⟨2199, 2207, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_57 :
    b5art5_00ba_evBoxOk 6 ⟨2207, 2215, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_58 :
    b5art5_00ba_evBoxOk 6 ⟨2215, 2223, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_59 :
    b5art5_00ba_evBoxOk 6 ⟨2223, 2231, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_60 :
    b5art5_00ba_evBoxOk 6 ⟨2231, 2239, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_61 :
    b5art5_00ba_evBoxOk 6 ⟨2239, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_62 :
    b5art5_00ba_evBoxOk 6 ⟨2247, 2255, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_63 :
    b5art5_00ba_evBoxOk 6 ⟨2255, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_64 :
    b5art5_00ba_evBoxOk 6 ⟨2263, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_65 :
    b5art5_00ba_evBoxOk 6 ⟨2271, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_66 :
    b5art5_00ba_evBoxOk 6 ⟨2279, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_67 :
    b5art5_00ba_evBoxOk 6 ⟨2287, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_68 :
    b5art5_00ba_evBoxOk 6 ⟨2295, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_69 :
    b5art5_00ba_evBoxOk 6 ⟨2303, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_70 :
    b5art5_00ba_evBoxOk 6 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_71 :
    b5art5_00ba_evBoxOk 6 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_72 :
    b5art5_00ba_evBoxOk 6 ⟨2327, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_73 :
    b5art5_00ba_evBoxOk 6 ⟨2335, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_74 :
    b5art5_00ba_evBoxOk 6 ⟨2343, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_75 :
    b5art5_00ba_evBoxOk 6 ⟨2351, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_76 :
    b5art5_00ba_evBoxOk 6 ⟨2359, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_77 :
    b5art5_00ba_evBoxOk 6 ⟨2367, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_78 :
    b5art5_00ba_evBoxOk 6 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_79 :
    b5art5_00ba_evBoxOk 6 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_80 :
    b5art5_00ba_evBoxOk 6 ⟨2391, 2399, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_81 :
    b5art5_00ba_evBoxOk 6 ⟨2399, 2407, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_82 :
    b5art5_00ba_evBoxOk 6 ⟨2407, 2411, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_83 :
    b5art5_00ba_evBoxOk 6 ⟨2411, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_84 :
    b5art5_00ba_evBoxOk 6 ⟨2415, 2419, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_85 :
    b5art5_00ba_evBoxOk 6 ⟨2419, 2423, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_86 :
    b5art5_00ba_evBoxOk 6 ⟨2423, 2427, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_87 :
    b5art5_00ba_evBoxOk 6 ⟨2427, 2431, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_88 :
    b5art5_00ba_evBoxOk 6 ⟨2431, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_89 :
    b5art5_00ba_evBoxOk 6 ⟨2435, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_90 :
    b5art5_00ba_evBoxOk 6 ⟨2439, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_91 :
    b5art5_00ba_evBoxOk 6 ⟨2443, 2447, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_92 :
    b5art5_00ba_evBoxOk 6 ⟨2447, 2451, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_93 :
    b5art5_00ba_evBoxOk 6 ⟨2451, 2455, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_94 :
    b5art5_00ba_evBoxOk 6 ⟨2455, 2459, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_95 :
    b5art5_00ba_evBoxOk 6 ⟨2459, 2463, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_96 :
    b5art5_00ba_evBoxOk 6 ⟨2463, 2467, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_97 :
    b5art5_00ba_evBoxOk 6 ⟨2467, 2471, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_98 :
    b5art5_00ba_evBoxOk 6 ⟨2471, 2475, 256, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_99 :
    b5art5_00ba_evBoxOk 6 ⟨2475, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_100 :
    b5art5_00ba_evBoxOk 6 ⟨2477, 2479, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_101 :
    b5art5_00ba_evBoxOk 6 ⟨2479, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_102 :
    b5art5_00ba_evBoxOk 6 ⟨2481, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_103 :
    b5art5_00ba_evBoxOk 6 ⟨2483, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_104 :
    b5art5_00ba_evBoxOk 6 ⟨2485, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_105 :
    b5art5_00ba_evBoxOk 6 ⟨2487, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_106 :
    b5art5_00ba_evBoxOk 6 ⟨2489, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_107 :
    b5art5_00ba_evBoxOk 6 ⟨2491, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_108 :
    b5art5_00ba_evBoxOk 6 ⟨2493, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_109 :
    b5art5_00ba_evBoxOk 6 ⟨2495, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_110 :
    b5art5_00ba_evBoxOk 6 ⟨2497, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_111 :
    b5art5_00ba_evBoxOk 6 ⟨2499, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_112 :
    b5art5_00ba_evBoxOk 6 ⟨2501, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_113 :
    b5art5_00ba_evBoxOk 6 ⟨2503, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_114 :
    b5art5_00ba_evBoxOk 6 ⟨2505, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_115 :
    b5art5_00ba_evBoxOk 6 ⟨2507, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_116 :
    b5art5_00ba_evBoxOk 6 ⟨2509, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_117 :
    b5art5_00ba_evBoxOk 6 ⟨2511, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_118 :
    b5art5_00ba_evBoxOk 6 ⟨2513, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_119 :
    b5art5_00ba_evBoxOk 6 ⟨2515, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_120 :
    b5art5_00ba_evBoxOk 6 ⟨2517, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_121 :
    b5art5_00ba_evBoxOk 6 ⟨2519, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_122 :
    b5art5_00ba_evBoxOk 6 ⟨2521, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_123 :
    b5art5_00ba_evBoxOk 6 ⟨2523, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_124 :
    b5art5_00ba_evBoxOk 6 ⟨2525, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_125 :
    b5art5_00ba_evBoxOk 6 ⟨2527, 2529, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_126 :
    b5art5_00ba_evBoxOk 6 ⟨2529, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_127 :
    b5art5_00ba_evBoxOk 6 ⟨2531, 2533, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_128 :
    b5art5_00ba_evBoxOk 6 ⟨2533, 2537, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_129 :
    b5art5_00ba_evBoxOk 6 ⟨2537, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_130 :
    b5art5_00ba_evBoxOk 6 ⟨2541, 2545, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_131 :
    b5art5_00ba_evBoxOk 6 ⟨2545, 2549, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_132 :
    b5art5_00ba_evBoxOk 6 ⟨2549, 2553, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_133 :
    b5art5_00ba_evBoxOk 6 ⟨2553, 2557, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_134 :
    b5art5_00ba_evBoxOk 6 ⟨2557, 2561, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_135 :
    b5art5_00ba_evBoxOk 6 ⟨2561, 2565, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_136 :
    b5art5_00ba_evBoxOk 6 ⟨2565, 2569, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_137 :
    b5art5_00ba_evBoxOk 6 ⟨2569, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_138 :
    b5art5_00ba_evBoxOk 6 ⟨2573, 2577, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_139 :
    b5art5_00ba_evBoxOk 6 ⟨2577, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_140 :
    b5art5_00ba_evBoxOk 6 ⟨2581, 2585, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_141 :
    b5art5_00ba_evBoxOk 6 ⟨2585, 2589, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_142 :
    b5art5_00ba_evBoxOk 6 ⟨2589, 2593, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_143 :
    b5art5_00ba_evBoxOk 6 ⟨2593, 2597, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_144 :
    b5art5_00ba_evBoxOk 6 ⟨2597, 2605, 256, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_145 :
    b5art5_00ba_evBoxOk 6 ⟨2605, 2613, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_146 :
    b5art5_00ba_evBoxOk 6 ⟨2613, 2621, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_147 :
    b5art5_00ba_evBoxOk 6 ⟨2621, 2629, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_148 :
    b5art5_00ba_evBoxOk 6 ⟨2629, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_149 :
    b5art5_00ba_evBoxOk 6 ⟨2637, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_150 :
    b5art5_00ba_evBoxOk 6 ⟨2645, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_151 :
    b5art5_00ba_evBoxOk 6 ⟨2653, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_152 :
    b5art5_00ba_evBoxOk 6 ⟨2661, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_153 :
    b5art5_00ba_evBoxOk 6 ⟨2669, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_154 :
    b5art5_00ba_evBoxOk 6 ⟨2677, 2685, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_155 :
    b5art5_00ba_evBoxOk 6 ⟨2685, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_156 :
    b5art5_00ba_evBoxOk 6 ⟨2693, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_157 :
    b5art5_00ba_evBoxOk 6 ⟨2701, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_158 :
    b5art5_00ba_evBoxOk 6 ⟨2709, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_159 :
    b5art5_00ba_evBoxOk 6 ⟨2717, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_160 :
    b5art5_00ba_evBoxOk 6 ⟨2725, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_161 :
    b5art5_00ba_evBoxOk 6 ⟨2733, 2741, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_162 :
    b5art5_00ba_evBoxOk 6 ⟨2741, 2749, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_163 :
    b5art5_00ba_evBoxOk 6 ⟨2749, 2757, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_164 :
    b5art5_00ba_evBoxOk 6 ⟨2757, 2765, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_165 :
    b5art5_00ba_evBoxOk 6 ⟨2765, 2773, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_166 :
    b5art5_00ba_evBoxOk 6 ⟨2773, 2781, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_167 :
    b5art5_00ba_evBoxOk 6 ⟨2781, 2789, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_168 :
    b5art5_00ba_evBoxOk 6 ⟨2789, 2797, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_169 :
    b5art5_00ba_evBoxOk 6 ⟨2797, 2813, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_170 :
    b5art5_00ba_evBoxOk 6 ⟨2813, 2829, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_171 :
    b5art5_00ba_evBoxOk 6 ⟨2829, 2845, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_172 :
    b5art5_00ba_evBoxOk 6 ⟨2845, 2861, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_173 :
    b5art5_00ba_evBoxOk 6 ⟨2861, 2877, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_174 :
    b5art5_00ba_evBoxOk 6 ⟨2877, 2893, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_175 :
    b5art5_00ba_evBoxOk 6 ⟨2893, 2909, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_176 :
    b5art5_00ba_evBoxOk 6 ⟨2909, 2925, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_177 :
    b5art5_00ba_evBoxOk 6 ⟨2925, 2941, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_178 :
    b5art5_00ba_evBoxOk 6 ⟨2941, 2957, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_179 :
    b5art5_00ba_evBoxOk 6 ⟨2957, 2973, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_180 :
    b5art5_00ba_evBoxOk 6 ⟨2973, 2989, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_181 :
    b5art5_00ba_evBoxOk 6 ⟨2989, 3005, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_182 :
    b5art5_00ba_evBoxOk 6 ⟨3005, 3021, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_183 :
    b5art5_00ba_evBoxOk 6 ⟨3021, 3037, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_184 :
    b5art5_00ba_evBoxOk 6 ⟨3037, 3053, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_185 :
    b5art5_00ba_evBoxOk 6 ⟨3053, 3069, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_186 :
    b5art5_00ba_evBoxOk 6 ⟨3069, 3085, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_187 :
    b5art5_00ba_evBoxOk 6 ⟨3085, 3101, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_188 :
    b5art5_00ba_evBoxOk 6 ⟨3101, 3117, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_189 :
    b5art5_00ba_evBoxOk 6 ⟨3117, 3133, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_190 :
    b5art5_00ba_evBoxOk 6 ⟨3133, 3149, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_191 :
    b5art5_00ba_evBoxOk 6 ⟨3149, 3165, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_192 :
    b5art5_00ba_evBoxOk 6 ⟨3165, 3181, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_193 :
    b5art5_00ba_evBoxOk 6 ⟨3181, 3197, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_194 :
    b5art5_00ba_evBoxOk 6 ⟨3197, 3213, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_195 :
    b5art5_00ba_evBoxOk 6 ⟨3213, 3229, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_196 :
    b5art5_00ba_evBoxOk 6 ⟨3229, 3245, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_197 :
    b5art5_00ba_evBoxOk 6 ⟨3245, 3261, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_198 :
    b5art5_00ba_evBoxOk 6 ⟨3261, 3277, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_199 :
    b5art5_00ba_evBoxOk 6 ⟨3277, 3293, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_200 :
    b5art5_00ba_evBoxOk 6 ⟨3293, 3309, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_201 :
    b5art5_00ba_evBoxOk 6 ⟨3309, 3325, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_202 :
    b5art5_00ba_evBoxOk 6 ⟨3325, 3341, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_203 :
    b5art5_00ba_evBoxOk 6 ⟨3341, 3357, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_204 :
    b5art5_00ba_evBoxOk 6 ⟨3357, 3373, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_205 :
    b5art5_00ba_evBoxOk 6 ⟨3373, 3389, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_206 :
    b5art5_00ba_evBoxOk 6 ⟨3389, 3405, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_207 :
    b5art5_00ba_evBoxOk 6 ⟨3405, 3421, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_208 :
    b5art5_00ba_evBoxOk 6 ⟨3421, 3437, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_209 :
    b5art5_00ba_evBoxOk 6 ⟨3437, 3453, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_210 :
    b5art5_00ba_evBoxOk 6 ⟨3453, 3469, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_211 :
    b5art5_00ba_evBoxOk 6 ⟨3469, 3485, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_212 :
    b5art5_00ba_evBoxOk 6 ⟨3485, 3517, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_213 :
    b5art5_00ba_evBoxOk 6 ⟨3517, 3549, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_214 :
    b5art5_00ba_evBoxOk 6 ⟨3549, 3581, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_215 :
    b5art5_00ba_evBoxOk 6 ⟨3581, 3613, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_216 :
    b5art5_00ba_evBoxOk 6 ⟨3613, 3645, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_217 :
    b5art5_00ba_evBoxOk 6 ⟨3645, 3677, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_218 :
    b5art5_00ba_evBoxOk 6 ⟨3677, 3709, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_219 :
    b5art5_00ba_evBoxOk 6 ⟨3709, 3741, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_220 :
    b5art5_00ba_evBoxOk 6 ⟨3741, 3773, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_221 :
    b5art5_00ba_evBoxOk 6 ⟨3773, 3805, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_222 :
    b5art5_00ba_evBoxOk 6 ⟨3805, 3837, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_223 :
    b5art5_00ba_evBoxOk 6 ⟨3837, 3869, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_224 :
    b5art5_00ba_evBoxOk 6 ⟨3869, 3901, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_225 :
    b5art5_00ba_evBoxOk 6 ⟨3901, 3933, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_226 :
    b5art5_00ba_evBoxOk 6 ⟨3933, 3965, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_227 :
    b5art5_00ba_evBoxOk 6 ⟨3965, 3997, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_228 :
    b5art5_00ba_evBoxOk 6 ⟨3997, 4029, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_229 :
    b5art5_00ba_evBoxOk 6 ⟨4029, 4061, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_230 :
    b5art5_00ba_evBoxOk 6 ⟨4061, 4093, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_231 :
    b5art5_00ba_evBoxOk 6 ⟨4093, 4125, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_232 :
    b5art5_00ba_evBoxOk 6 ⟨4125, 4157, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_233 :
    b5art5_00ba_evBoxOk 6 ⟨4157, 4189, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_234 :
    b5art5_00ba_evBoxOk 6 ⟨4189, 4221, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_235 :
    b5art5_00ba_evBoxOk 6 ⟨4221, 4253, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_236 :
    b5art5_00ba_evBoxOk 6 ⟨4253, 4285, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_237 :
    b5art5_00ba_evBoxOk 6 ⟨4285, 4317, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_238 :
    b5art5_00ba_evBoxOk 6 ⟨4317, 4349, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_239 :
    b5art5_00ba_evBoxOk 6 ⟨4349, 4413, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_240 :
    b5art5_00ba_evBoxOk 6 ⟨4413, 4477, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_241 :
    b5art5_00ba_evBoxOk 6 ⟨4477, 4541, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_242 :
    b5art5_00ba_evBoxOk 6 ⟨4541, 4605, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_243 :
    b5art5_00ba_evBoxOk 6 ⟨4605, 4669, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_244 :
    b5art5_00ba_evBoxOk 6 ⟨4669, 4733, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_245 :
    b5art5_00ba_evBoxOk 6 ⟨4733, 4797, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_246 :
    b5art5_00ba_evBoxOk 6 ⟨4797, 4861, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_247 :
    b5art5_00ba_evBoxOk 6 ⟨4861, 4925, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_248 :
    b5art5_00ba_evBoxOk 6 ⟨4925, 4989, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_249 :
    b5art5_00ba_evBoxOk 6 ⟨4989, 5053, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_250 :
    b5art5_00ba_evBoxOk 6 ⟨5053, 5117, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_251 :
    b5art5_00ba_evBoxOk 6 ⟨5117, 5181, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_252 :
    b5art5_00ba_evBoxOk 6 ⟨5181, 5245, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_253 :
    b5art5_00ba_evBoxOk 6 ⟨5245, 5309, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_254 :
    b5art5_00ba_evBoxOk 6 ⟨5309, 5373, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_255 :
    b5art5_00ba_evBoxOk 6 ⟨5373, 5437, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_256 :
    b5art5_00ba_evBoxOk 6 ⟨5437, 5501, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_257 :
    b5art5_00ba_evBoxOk 6 ⟨5501, 5565, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_258 :
    b5art5_00ba_evBoxOk 6 ⟨5565, 5629, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_259 :
    b5art5_00ba_evBoxOk 6 ⟨5629, 5693, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_260 :
    b5art5_00ba_evBoxOk 6 ⟨5693, 5821, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_261 :
    b5art5_00ba_evBoxOk 6 ⟨5821, 5949, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_262 :
    b5art5_00ba_evBoxOk 6 ⟨5949, 6077, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_263 :
    b5art5_00ba_evBoxOk 6 ⟨6077, 6205, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_264 :
    b5art5_00ba_evBoxOk 6 ⟨6205, 6333, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_265 :
    b5art5_00ba_evBoxOk 6 ⟨6333, 6461, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_266 :
    b5art5_00ba_evBoxOk 6 ⟨6461, 6589, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_267 :
    b5art5_00ba_evBoxOk 6 ⟨6589, 6717, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_268 :
    b5art5_00ba_evBoxOk 6 ⟨6717, 6845, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_269 :
    b5art5_00ba_evBoxOk 6 ⟨6845, 6973, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_270 :
    b5art5_00ba_evBoxOk 6 ⟨6973, 7101, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_271 :
    b5art5_00ba_evBoxOk 6 ⟨7101, 7229, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_272 :
    b5art5_00ba_evBoxOk 6 ⟨7229, 7357, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_273 :
    b5art5_00ba_evBoxOk 6 ⟨7357, 7485, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_274 :
    b5art5_00ba_evBoxOk 6 ⟨7485, 7613, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_275 :
    b5art5_00ba_evBoxOk 6 ⟨7613, 7741, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_276 :
    b5art5_00ba_evBoxOk 6 ⟨7741, 7869, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_277 :
    b5art5_00ba_evBoxOk 6 ⟨7869, 7997, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_278 :
    b5art5_00ba_evBoxOk 6 ⟨7997, 8125, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_279 :
    b5art5_00ba_evBoxOk 6 ⟨8125, 8253, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_280 :
    b5art5_00ba_evBoxOk 6 ⟨8253, 8381, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_281 :
    b5art5_00ba_evBoxOk 6 ⟨8381, 8637, 256, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_282 :
    b5art5_00ba_evBoxOk 6 ⟨8637, 8893, 256, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_283 :
    b5art5_00ba_evBoxOk 6 ⟨8893, 9149, 256, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_284 :
    b5art5_00ba_evBoxOk 6 ⟨9149, 9405, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_285 :
    b5art5_00ba_evBoxOk 6 ⟨9405, 9661, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_286 :
    b5art5_00ba_evBoxOk 6 ⟨9661, 9917, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_287 :
    b5art5_00ba_evBoxOk 6 ⟨9917, 10173, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_288 :
    b5art5_00ba_evBoxOk 6 ⟨10173, 10429, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_289 :
    b5art5_00ba_evBoxOk 6 ⟨10429, 10685, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_290 :
    b5art5_00ba_evBoxOk 6 ⟨10685, 10941, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_291 :
    b5art5_00ba_evBoxOk 6 ⟨10941, 11197, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_292 :
    b5art5_00ba_evBoxOk 6 ⟨11197, 11453, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_293 :
    b5art5_00ba_evBoxOk 6 ⟨11453, 11709, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_294 :
    b5art5_00ba_evBoxOk 6 ⟨11709, 11965, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_295 :
    b5art5_00ba_evBoxOk 6 ⟨11965, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_m11 b5art5_00ba_m12 b5art5_00ba_m22
      b5art5_00ba_m11Col b5art5_00ba_m12Col b5art5_00ba_m22Col
      b5art5_00ba_hsI b5art5_00ba_hσI b5art5_00ba_heI
      6 48 1
      2231 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_m11 b5art5_00ba_m12 b5art5_00ba_m22
      b5art5_00ba_m11Col b5art5_00ba_m12Col b5art5_00ba_m22Col
      b5art5_00ba_hsI b5art5_00ba_hσI b5art5_00ba_heI
      6 48 1
      7 1 (b5art5_00ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_59 <|
  hr
private theorem b5art5_00ba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_m11 b5art5_00ba_m12 b5art5_00ba_m22
      b5art5_00ba_m11Col b5art5_00ba_m12Col b5art5_00ba_m22Col
      b5art5_00ba_hsI b5art5_00ba_hσI b5art5_00ba_heI
      6 48 1
      2517 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_m11 b5art5_00ba_m12 b5art5_00ba_m22
      b5art5_00ba_m11Col b5art5_00ba_m12Col b5art5_00ba_m22Col
      b5art5_00ba_hsI b5art5_00ba_hσI b5art5_00ba_heI
      6 48 1
      2231 256 (b5art5_00ba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_119 <|
  hr
private theorem b5art5_00ba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_m11 b5art5_00ba_m12 b5art5_00ba_m22
      b5art5_00ba_m11Col b5art5_00ba_m12Col b5art5_00ba_m22Col
      b5art5_00ba_hsI b5art5_00ba_hσI b5art5_00ba_heI
      6 48 1
      2973 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_m11 b5art5_00ba_m12 b5art5_00ba_m22
      b5art5_00ba_m11Col b5art5_00ba_m12Col b5art5_00ba_m22Col
      b5art5_00ba_hsI b5art5_00ba_hσI b5art5_00ba_heI
      6 48 1
      2517 256 (b5art5_00ba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_179 <|
  hr
private theorem b5art5_00ba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_m11 b5art5_00ba_m12 b5art5_00ba_m22
      b5art5_00ba_m11Col b5art5_00ba_m12Col b5art5_00ba_m22Col
      b5art5_00ba_hsI b5art5_00ba_hσI b5art5_00ba_heI
      6 48 1
      4413 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_m11 b5art5_00ba_m12 b5art5_00ba_m22
      b5art5_00ba_m11Col b5art5_00ba_m12Col b5art5_00ba_m22Col
      b5art5_00ba_hsI b5art5_00ba_hσI b5art5_00ba_heI
      6 48 1
      2973 256 (b5art5_00ba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_239 <|
  hr
private theorem b5art5_00ba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_m11 b5art5_00ba_m12 b5art5_00ba_m22
      b5art5_00ba_m11Col b5art5_00ba_m12Col b5art5_00ba_m22Col
      b5art5_00ba_hsI b5art5_00ba_hσI b5art5_00ba_heI
      6 48 1
      4413 256 b5art5_00ba_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_ev6_295 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5art5_00ba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_m11 b5art5_00ba_m12 b5art5_00ba_m22
      b5art5_00ba_m11Col b5art5_00ba_m12Col b5art5_00ba_m22Col
      b5art5_00ba_hsI b5art5_00ba_hσI b5art5_00ba_heI
      6 48 1
      7 1 b5art5_00ba_ev6_boxes = true :=
  b5art5_00ba_ev6_ok_s0 <|
  b5art5_00ba_ev6_ok_s1 <|
  b5art5_00ba_ev6_ok_s2 <|
  b5art5_00ba_ev6_ok_s3 <|
  b5art5_00ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
