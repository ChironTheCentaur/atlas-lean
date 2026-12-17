/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103aCore

/-!
# Mixed Even Chunk 3 for `[0.5177,0.51805]x[1.394,1.3945]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6p1_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1_03a_ev6_0 :
    b6p1_03a_evBoxOk 6 ⟨1792, 1793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_1 :
    b6p1_03a_evBoxOk 6 ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_2 :
    b6p1_03a_evBoxOk 6 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_3 :
    b6p1_03a_evBoxOk 6 ⟨1797, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_4 :
    b6p1_03a_evBoxOk 6 ⟨1799, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_5 :
    b6p1_03a_evBoxOk 6 ⟨1801, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_6 :
    b6p1_03a_evBoxOk 6 ⟨1803, 1807, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_7 :
    b6p1_03a_evBoxOk 6 ⟨1807, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_8 :
    b6p1_03a_evBoxOk 6 ⟨1811, 1815, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_9 :
    b6p1_03a_evBoxOk 6 ⟨1815, 1819, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_10 :
    b6p1_03a_evBoxOk 6 ⟨1819, 1823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_11 :
    b6p1_03a_evBoxOk 6 ⟨1823, 1827, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_12 :
    b6p1_03a_evBoxOk 6 ⟨1827, 1831, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_13 :
    b6p1_03a_evBoxOk 6 ⟨1831, 1839, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_14 :
    b6p1_03a_evBoxOk 6 ⟨1839, 1847, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_15 :
    b6p1_03a_evBoxOk 6 ⟨1847, 1855, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_16 :
    b6p1_03a_evBoxOk 6 ⟨1855, 1863, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_17 :
    b6p1_03a_evBoxOk 6 ⟨1863, 1871, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_18 :
    b6p1_03a_evBoxOk 6 ⟨1871, 1879, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_19 :
    b6p1_03a_evBoxOk 6 ⟨1879, 1887, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_20 :
    b6p1_03a_evBoxOk 6 ⟨1887, 1895, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_21 :
    b6p1_03a_evBoxOk 6 ⟨1895, 1903, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_22 :
    b6p1_03a_evBoxOk 6 ⟨1903, 1911, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_23 :
    b6p1_03a_evBoxOk 6 ⟨1911, 1919, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_24 :
    b6p1_03a_evBoxOk 6 ⟨1919, 1927, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_25 :
    b6p1_03a_evBoxOk 6 ⟨1927, 1935, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_26 :
    b6p1_03a_evBoxOk 6 ⟨1935, 1943, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_27 :
    b6p1_03a_evBoxOk 6 ⟨1943, 1951, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_28 :
    b6p1_03a_evBoxOk 6 ⟨1951, 1959, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_29 :
    b6p1_03a_evBoxOk 6 ⟨1959, 1967, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_30 :
    b6p1_03a_evBoxOk 6 ⟨1967, 1975, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_31 :
    b6p1_03a_evBoxOk 6 ⟨1975, 1983, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_32 :
    b6p1_03a_evBoxOk 6 ⟨1983, 1991, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_33 :
    b6p1_03a_evBoxOk 6 ⟨1991, 1999, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_34 :
    b6p1_03a_evBoxOk 6 ⟨1999, 2007, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_35 :
    b6p1_03a_evBoxOk 6 ⟨2007, 2015, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_36 :
    b6p1_03a_evBoxOk 6 ⟨2015, 2023, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_37 :
    b6p1_03a_evBoxOk 6 ⟨2023, 2031, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_38 :
    b6p1_03a_evBoxOk 6 ⟨2031, 2039, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_39 :
    b6p1_03a_evBoxOk 6 ⟨2039, 2047, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_40 :
    b6p1_03a_evBoxOk 6 ⟨2047, 2055, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_41 :
    b6p1_03a_evBoxOk 6 ⟨2055, 2063, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_42 :
    b6p1_03a_evBoxOk 6 ⟨2063, 2071, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_43 :
    b6p1_03a_evBoxOk 6 ⟨2071, 2079, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_44 :
    b6p1_03a_evBoxOk 6 ⟨2079, 2087, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_45 :
    b6p1_03a_evBoxOk 6 ⟨2087, 2095, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_46 :
    b6p1_03a_evBoxOk 6 ⟨2095, 2103, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_47 :
    b6p1_03a_evBoxOk 6 ⟨2103, 2111, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_48 :
    b6p1_03a_evBoxOk 6 ⟨2111, 2119, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_49 :
    b6p1_03a_evBoxOk 6 ⟨2119, 2127, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_50 :
    b6p1_03a_evBoxOk 6 ⟨2127, 2135, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_51 :
    b6p1_03a_evBoxOk 6 ⟨2135, 2143, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_52 :
    b6p1_03a_evBoxOk 6 ⟨2143, 2151, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_53 :
    b6p1_03a_evBoxOk 6 ⟨2151, 2159, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_54 :
    b6p1_03a_evBoxOk 6 ⟨2159, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_55 :
    b6p1_03a_evBoxOk 6 ⟨2167, 2175, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_56 :
    b6p1_03a_evBoxOk 6 ⟨2175, 2183, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_57 :
    b6p1_03a_evBoxOk 6 ⟨2183, 2191, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_58 :
    b6p1_03a_evBoxOk 6 ⟨2191, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_59 :
    b6p1_03a_evBoxOk 6 ⟨2199, 2207, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_60 :
    b6p1_03a_evBoxOk 6 ⟨2207, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_61 :
    b6p1_03a_evBoxOk 6 ⟨2215, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_62 :
    b6p1_03a_evBoxOk 6 ⟨2223, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_63 :
    b6p1_03a_evBoxOk 6 ⟨2231, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_64 :
    b6p1_03a_evBoxOk 6 ⟨2239, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_65 :
    b6p1_03a_evBoxOk 6 ⟨2247, 2255, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_66 :
    b6p1_03a_evBoxOk 6 ⟨2255, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_67 :
    b6p1_03a_evBoxOk 6 ⟨2263, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_68 :
    b6p1_03a_evBoxOk 6 ⟨2271, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_69 :
    b6p1_03a_evBoxOk 6 ⟨2279, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_70 :
    b6p1_03a_evBoxOk 6 ⟨2287, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_71 :
    b6p1_03a_evBoxOk 6 ⟨2295, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_72 :
    b6p1_03a_evBoxOk 6 ⟨2303, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_73 :
    b6p1_03a_evBoxOk 6 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_74 :
    b6p1_03a_evBoxOk 6 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_75 :
    b6p1_03a_evBoxOk 6 ⟨2327, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_76 :
    b6p1_03a_evBoxOk 6 ⟨2335, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_77 :
    b6p1_03a_evBoxOk 6 ⟨2343, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_78 :
    b6p1_03a_evBoxOk 6 ⟨2351, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_79 :
    b6p1_03a_evBoxOk 6 ⟨2359, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_80 :
    b6p1_03a_evBoxOk 6 ⟨2367, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_81 :
    b6p1_03a_evBoxOk 6 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_82 :
    b6p1_03a_evBoxOk 6 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_83 :
    b6p1_03a_evBoxOk 6 ⟨2391, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_84 :
    b6p1_03a_evBoxOk 6 ⟨2399, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_85 :
    b6p1_03a_evBoxOk 6 ⟨2407, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_86 :
    b6p1_03a_evBoxOk 6 ⟨2415, 2423, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_87 :
    b6p1_03a_evBoxOk 6 ⟨2423, 2431, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_88 :
    b6p1_03a_evBoxOk 6 ⟨2431, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_89 :
    b6p1_03a_evBoxOk 6 ⟨2439, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_90 :
    b6p1_03a_evBoxOk 6 ⟨2447, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_91 :
    b6p1_03a_evBoxOk 6 ⟨2455, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_92 :
    b6p1_03a_evBoxOk 6 ⟨2463, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_93 :
    b6p1_03a_evBoxOk 6 ⟨2471, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_94 :
    b6p1_03a_evBoxOk 6 ⟨2479, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_95 :
    b6p1_03a_evBoxOk 6 ⟨2487, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_96 :
    b6p1_03a_evBoxOk 6 ⟨2495, 2503, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_97 :
    b6p1_03a_evBoxOk 6 ⟨2503, 2511, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_98 :
    b6p1_03a_evBoxOk 6 ⟨2511, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_99 :
    b6p1_03a_evBoxOk 6 ⟨2519, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_100 :
    b6p1_03a_evBoxOk 6 ⟨2527, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_101 :
    b6p1_03a_evBoxOk 6 ⟨2535, 2539, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_102 :
    b6p1_03a_evBoxOk 6 ⟨2539, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_103 :
    b6p1_03a_evBoxOk 6 ⟨2543, 2547, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_104 :
    b6p1_03a_evBoxOk 6 ⟨2547, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_105 :
    b6p1_03a_evBoxOk 6 ⟨2551, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_106 :
    b6p1_03a_evBoxOk 6 ⟨2555, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_107 :
    b6p1_03a_evBoxOk 6 ⟨2559, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_108 :
    b6p1_03a_evBoxOk 6 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_109 :
    b6p1_03a_evBoxOk 6 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_110 :
    b6p1_03a_evBoxOk 6 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_111 :
    b6p1_03a_evBoxOk 6 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_112 :
    b6p1_03a_evBoxOk 6 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_113 :
    b6p1_03a_evBoxOk 6 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_114 :
    b6p1_03a_evBoxOk 6 ⟨2587, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_115 :
    b6p1_03a_evBoxOk 6 ⟨2591, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_116 :
    b6p1_03a_evBoxOk 6 ⟨2595, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_117 :
    b6p1_03a_evBoxOk 6 ⟨2599, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_118 :
    b6p1_03a_evBoxOk 6 ⟨2603, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_119 :
    b6p1_03a_evBoxOk 6 ⟨2607, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_120 :
    b6p1_03a_evBoxOk 6 ⟨2611, 2615, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_121 :
    b6p1_03a_evBoxOk 6 ⟨2615, 2619, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_122 :
    b6p1_03a_evBoxOk 6 ⟨2619, 2623, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_123 :
    b6p1_03a_evBoxOk 6 ⟨2623, 2627, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_124 :
    b6p1_03a_evBoxOk 6 ⟨2627, 2631, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_125 :
    b6p1_03a_evBoxOk 6 ⟨2631, 2635, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_126 :
    b6p1_03a_evBoxOk 6 ⟨2635, 2639, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_127 :
    b6p1_03a_evBoxOk 6 ⟨2639, 2643, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_128 :
    b6p1_03a_evBoxOk 6 ⟨2643, 2647, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_129 :
    b6p1_03a_evBoxOk 6 ⟨2647, 2651, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_130 :
    b6p1_03a_evBoxOk 6 ⟨2651, 2655, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_131 :
    b6p1_03a_evBoxOk 6 ⟨2655, 2659, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_132 :
    b6p1_03a_evBoxOk 6 ⟨2659, 2663, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_133 :
    b6p1_03a_evBoxOk 6 ⟨2663, 2667, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_134 :
    b6p1_03a_evBoxOk 6 ⟨2667, 2671, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_135 :
    b6p1_03a_evBoxOk 6 ⟨2671, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_136 :
    b6p1_03a_evBoxOk 6 ⟨2675, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_137 :
    b6p1_03a_evBoxOk 6 ⟨2679, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_138 :
    b6p1_03a_evBoxOk 6 ⟨2683, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_139 :
    b6p1_03a_evBoxOk 6 ⟨2687, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_140 :
    b6p1_03a_evBoxOk 6 ⟨2691, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_141 :
    b6p1_03a_evBoxOk 6 ⟨2695, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_142 :
    b6p1_03a_evBoxOk 6 ⟨2699, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_143 :
    b6p1_03a_evBoxOk 6 ⟨2703, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_144 :
    b6p1_03a_evBoxOk 6 ⟨2707, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_145 :
    b6p1_03a_evBoxOk 6 ⟨2711, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_146 :
    b6p1_03a_evBoxOk 6 ⟨2715, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_147 :
    b6p1_03a_evBoxOk 6 ⟨2719, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_148 :
    b6p1_03a_evBoxOk 6 ⟨2723, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_149 :
    b6p1_03a_evBoxOk 6 ⟨2727, 2735, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_150 :
    b6p1_03a_evBoxOk 6 ⟨2735, 2743, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_151 :
    b6p1_03a_evBoxOk 6 ⟨2743, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_152 :
    b6p1_03a_evBoxOk 6 ⟨2751, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_153 :
    b6p1_03a_evBoxOk 6 ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_154 :
    b6p1_03a_evBoxOk 6 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_155 :
    b6p1_03a_evBoxOk 6 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_156 :
    b6p1_03a_evBoxOk 6 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_157 :
    b6p1_03a_evBoxOk 6 ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_158 :
    b6p1_03a_evBoxOk 6 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_159 :
    b6p1_03a_evBoxOk 6 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_160 :
    b6p1_03a_evBoxOk 6 ⟨2815, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_161 :
    b6p1_03a_evBoxOk 6 ⟨2823, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_162 :
    b6p1_03a_evBoxOk 6 ⟨2831, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_163 :
    b6p1_03a_evBoxOk 6 ⟨2839, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_164 :
    b6p1_03a_evBoxOk 6 ⟨2847, 2855, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_165 :
    b6p1_03a_evBoxOk 6 ⟨2855, 2863, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_166 :
    b6p1_03a_evBoxOk 6 ⟨2863, 2871, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_167 :
    b6p1_03a_evBoxOk 6 ⟨2871, 2879, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_168 :
    b6p1_03a_evBoxOk 6 ⟨2879, 2887, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_169 :
    b6p1_03a_evBoxOk 6 ⟨2887, 2895, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_170 :
    b6p1_03a_evBoxOk 6 ⟨2895, 2903, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_171 :
    b6p1_03a_evBoxOk 6 ⟨2903, 2911, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_172 :
    b6p1_03a_evBoxOk 6 ⟨2911, 2927, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_173 :
    b6p1_03a_evBoxOk 6 ⟨2927, 2943, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_174 :
    b6p1_03a_evBoxOk 6 ⟨2943, 2959, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_175 :
    b6p1_03a_evBoxOk 6 ⟨2959, 2975, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_176 :
    b6p1_03a_evBoxOk 6 ⟨2975, 2991, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_177 :
    b6p1_03a_evBoxOk 6 ⟨2991, 3007, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_178 :
    b6p1_03a_evBoxOk 6 ⟨3007, 3023, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_179 :
    b6p1_03a_evBoxOk 6 ⟨3023, 3039, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_180 :
    b6p1_03a_evBoxOk 6 ⟨3039, 3055, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_181 :
    b6p1_03a_evBoxOk 6 ⟨3055, 3071, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_182 :
    b6p1_03a_evBoxOk 6 ⟨3071, 3087, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_183 :
    b6p1_03a_evBoxOk 6 ⟨3087, 3103, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_184 :
    b6p1_03a_evBoxOk 6 ⟨3103, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_185 :
    b6p1_03a_evBoxOk 6 ⟨3119, 3135, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_186 :
    b6p1_03a_evBoxOk 6 ⟨3135, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_187 :
    b6p1_03a_evBoxOk 6 ⟨3151, 3167, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_188 :
    b6p1_03a_evBoxOk 6 ⟨3167, 3183, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_189 :
    b6p1_03a_evBoxOk 6 ⟨3183, 3199, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_190 :
    b6p1_03a_evBoxOk 6 ⟨3199, 3215, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_191 :
    b6p1_03a_evBoxOk 6 ⟨3215, 3231, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_192 :
    b6p1_03a_evBoxOk 6 ⟨3231, 3247, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_193 :
    b6p1_03a_evBoxOk 6 ⟨3247, 3263, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_194 :
    b6p1_03a_evBoxOk 6 ⟨3263, 3279, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_195 :
    b6p1_03a_evBoxOk 6 ⟨3279, 3295, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_196 :
    b6p1_03a_evBoxOk 6 ⟨3295, 3311, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_197 :
    b6p1_03a_evBoxOk 6 ⟨3311, 3343, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_198 :
    b6p1_03a_evBoxOk 6 ⟨3343, 3375, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_199 :
    b6p1_03a_evBoxOk 6 ⟨3375, 3407, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_200 :
    b6p1_03a_evBoxOk 6 ⟨3407, 3439, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_201 :
    b6p1_03a_evBoxOk 6 ⟨3439, 3471, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_202 :
    b6p1_03a_evBoxOk 6 ⟨3471, 3503, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_203 :
    b6p1_03a_evBoxOk 6 ⟨3503, 3535, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_204 :
    b6p1_03a_evBoxOk 6 ⟨3535, 3567, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_205 :
    b6p1_03a_evBoxOk 6 ⟨3567, 3599, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_206 :
    b6p1_03a_evBoxOk 6 ⟨3599, 3631, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_207 :
    b6p1_03a_evBoxOk 6 ⟨3631, 3663, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_208 :
    b6p1_03a_evBoxOk 6 ⟨3663, 3695, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_209 :
    b6p1_03a_evBoxOk 6 ⟨3695, 3727, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_210 :
    b6p1_03a_evBoxOk 6 ⟨3727, 3759, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_211 :
    b6p1_03a_evBoxOk 6 ⟨3759, 3791, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_212 :
    b6p1_03a_evBoxOk 6 ⟨3791, 3823, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_213 :
    b6p1_03a_evBoxOk 6 ⟨3823, 3855, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_214 :
    b6p1_03a_evBoxOk 6 ⟨3855, 3887, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_215 :
    b6p1_03a_evBoxOk 6 ⟨3887, 3919, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_216 :
    b6p1_03a_evBoxOk 6 ⟨3919, 3951, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_217 :
    b6p1_03a_evBoxOk 6 ⟨3951, 3983, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_218 :
    b6p1_03a_evBoxOk 6 ⟨3983, 4015, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_219 :
    b6p1_03a_evBoxOk 6 ⟨4015, 4047, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_220 :
    b6p1_03a_evBoxOk 6 ⟨4047, 4111, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_221 :
    b6p1_03a_evBoxOk 6 ⟨4111, 4175, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_222 :
    b6p1_03a_evBoxOk 6 ⟨4175, 4239, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_223 :
    b6p1_03a_evBoxOk 6 ⟨4239, 4303, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_224 :
    b6p1_03a_evBoxOk 6 ⟨4303, 4367, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_225 :
    b6p1_03a_evBoxOk 6 ⟨4367, 4431, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_226 :
    b6p1_03a_evBoxOk 6 ⟨4431, 4495, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_227 :
    b6p1_03a_evBoxOk 6 ⟨4495, 4559, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_228 :
    b6p1_03a_evBoxOk 6 ⟨4559, 4623, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_229 :
    b6p1_03a_evBoxOk 6 ⟨4623, 4687, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_230 :
    b6p1_03a_evBoxOk 6 ⟨4687, 4751, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_231 :
    b6p1_03a_evBoxOk 6 ⟨4751, 4815, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_232 :
    b6p1_03a_evBoxOk 6 ⟨4815, 4879, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_233 :
    b6p1_03a_evBoxOk 6 ⟨4879, 4943, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_234 :
    b6p1_03a_evBoxOk 6 ⟨4943, 5007, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_235 :
    b6p1_03a_evBoxOk 6 ⟨5007, 5071, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_236 :
    b6p1_03a_evBoxOk 6 ⟨5071, 5135, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_237 :
    b6p1_03a_evBoxOk 6 ⟨5135, 5199, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_238 :
    b6p1_03a_evBoxOk 6 ⟨5199, 5263, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_239 :
    b6p1_03a_evBoxOk 6 ⟨5263, 5391, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_240 :
    b6p1_03a_evBoxOk 6 ⟨5391, 5519, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_241 :
    b6p1_03a_evBoxOk 6 ⟨5519, 5647, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_242 :
    b6p1_03a_evBoxOk 6 ⟨5647, 5775, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_243 :
    b6p1_03a_evBoxOk 6 ⟨5775, 5903, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_244 :
    b6p1_03a_evBoxOk 6 ⟨5903, 6031, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_245 :
    b6p1_03a_evBoxOk 6 ⟨6031, 6159, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_246 :
    b6p1_03a_evBoxOk 6 ⟨6159, 6287, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_247 :
    b6p1_03a_evBoxOk 6 ⟨6287, 6415, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_248 :
    b6p1_03a_evBoxOk 6 ⟨6415, 6543, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_249 :
    b6p1_03a_evBoxOk 6 ⟨6543, 6671, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_250 :
    b6p1_03a_evBoxOk 6 ⟨6671, 6799, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_251 :
    b6p1_03a_evBoxOk 6 ⟨6799, 6927, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_252 :
    b6p1_03a_evBoxOk 6 ⟨6927, 7055, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_253 :
    b6p1_03a_evBoxOk 6 ⟨7055, 7183, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_254 :
    b6p1_03a_evBoxOk 6 ⟨7183, 7311, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_255 :
    b6p1_03a_evBoxOk 6 ⟨7311, 7439, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_256 :
    b6p1_03a_evBoxOk 6 ⟨7439, 7567, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_257 :
    b6p1_03a_evBoxOk 6 ⟨7567, 7695, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_258 :
    b6p1_03a_evBoxOk 6 ⟨7695, 7951, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_259 :
    b6p1_03a_evBoxOk 6 ⟨7951, 8207, 256, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_260 :
    b6p1_03a_evBoxOk 6 ⟨8207, 8463, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_261 :
    b6p1_03a_evBoxOk 6 ⟨8463, 8719, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_262 :
    b6p1_03a_evBoxOk 6 ⟨8719, 8975, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_263 :
    b6p1_03a_evBoxOk 6 ⟨8975, 9231, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_264 :
    b6p1_03a_evBoxOk 6 ⟨9231, 9487, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_265 :
    b6p1_03a_evBoxOk 6 ⟨9487, 9743, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_266 :
    b6p1_03a_evBoxOk 6 ⟨9743, 9999, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_267 :
    b6p1_03a_evBoxOk 6 ⟨9999, 10255, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_268 :
    b6p1_03a_evBoxOk 6 ⟨10255, 10511, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_269 :
    b6p1_03a_evBoxOk 6 ⟨10511, 10767, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_270 :
    b6p1_03a_evBoxOk 6 ⟨10767, 11023, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_271 :
    b6p1_03a_evBoxOk 6 ⟨11023, 11279, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_272 :
    b6p1_03a_evBoxOk 6 ⟨11279, 11535, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_273 :
    b6p1_03a_evBoxOk 6 ⟨11535, 11791, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_274 :
    b6p1_03a_evBoxOk 6 ⟨23582, 24079, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_275 :
    b6p1_03a_evBoxOk 6 ⟨24079, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_m11 b6p1_03a_m12 b6p1_03a_m22
      b6p1_03a_m11Col b6p1_03a_m12Col b6p1_03a_m22Col
      b6p1_03a_hsI b6p1_03a_hσI b6p1_03a_heI
      6 48 1
      2207 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_m11 b6p1_03a_m12 b6p1_03a_m22
      b6p1_03a_m11Col b6p1_03a_m12Col b6p1_03a_m22Col
      b6p1_03a_hsI b6p1_03a_hσI b6p1_03a_heI
      6 48 1
      7 1 (b6p1_03a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_59 <|
  hr
private theorem b6p1_03a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_m11 b6p1_03a_m12 b6p1_03a_m22
      b6p1_03a_m11Col b6p1_03a_m12Col b6p1_03a_m22Col
      b6p1_03a_hsI b6p1_03a_hσI b6p1_03a_heI
      6 48 1
      2611 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_m11 b6p1_03a_m12 b6p1_03a_m22
      b6p1_03a_m11Col b6p1_03a_m12Col b6p1_03a_m22Col
      b6p1_03a_hsI b6p1_03a_hσI b6p1_03a_heI
      6 48 1
      2207 256 (b6p1_03a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_119 <|
  hr
private theorem b6p1_03a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_m11 b6p1_03a_m12 b6p1_03a_m22
      b6p1_03a_m11Col b6p1_03a_m12Col b6p1_03a_m22Col
      b6p1_03a_hsI b6p1_03a_hσI b6p1_03a_heI
      6 48 1
      3039 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_m11 b6p1_03a_m12 b6p1_03a_m22
      b6p1_03a_m11Col b6p1_03a_m12Col b6p1_03a_m22Col
      b6p1_03a_hsI b6p1_03a_hσI b6p1_03a_heI
      6 48 1
      2611 256 (b6p1_03a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_179 <|
  hr
private theorem b6p1_03a_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_m11 b6p1_03a_m12 b6p1_03a_m22
      b6p1_03a_m11Col b6p1_03a_m12Col b6p1_03a_m22Col
      b6p1_03a_hsI b6p1_03a_hσI b6p1_03a_heI
      6 48 1
      5391 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_m11 b6p1_03a_m12 b6p1_03a_m22
      b6p1_03a_m11Col b6p1_03a_m12Col b6p1_03a_m22Col
      b6p1_03a_hsI b6p1_03a_hσI b6p1_03a_heI
      6 48 1
      3039 256 (b6p1_03a_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_239 <|
  hr
private theorem b6p1_03a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_m11 b6p1_03a_m12 b6p1_03a_m22
      b6p1_03a_m11Col b6p1_03a_m12Col b6p1_03a_m22Col
      b6p1_03a_hsI b6p1_03a_hσI b6p1_03a_heI
      6 48 1
      5391 256 b6p1_03a_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_ev6_275 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6p1_03a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_m11 b6p1_03a_m12 b6p1_03a_m22
      b6p1_03a_m11Col b6p1_03a_m12Col b6p1_03a_m22Col
      b6p1_03a_hsI b6p1_03a_hσI b6p1_03a_heI
      6 48 1
      7 1 b6p1_03a_ev6_boxes = true :=
  b6p1_03a_ev6_ok_s0 <|
  b6p1_03a_ev6_ok_s1 <|
  b6p1_03a_ev6_ok_s2 <|
  b6p1_03a_ev6_ok_s3 <|
  b6p1_03a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
