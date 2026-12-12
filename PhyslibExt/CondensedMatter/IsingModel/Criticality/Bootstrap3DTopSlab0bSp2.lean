/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bCore

/-!
# Single Spin Chunk 2 for `[0.51735, 0.51770] x [1.4250, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `top_0b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0b_sp6_0 :
    top_0b_boxOk 6 ⟨896, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_1 :
    top_0b_boxOk 6 ⟨897, 898, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_2 :
    top_0b_boxOk 6 ⟨1796, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_3 :
    top_0b_boxOk 6 ⟨1797, 1798, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_4 :
    top_0b_boxOk 6 ⟨1798, 1799, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_5 :
    top_0b_boxOk 6 ⟨1799, 1800, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_6 :
    top_0b_boxOk 6 ⟨1800, 1801, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_7 :
    top_0b_boxOk 6 ⟨1801, 1802, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_8 :
    top_0b_boxOk 6 ⟨1802, 1803, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_9 :
    top_0b_boxOk 6 ⟨1803, 1804, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_10 :
    top_0b_boxOk 6 ⟨1804, 1805, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_11 :
    top_0b_boxOk 6 ⟨1805, 1806, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_12 :
    top_0b_boxOk 6 ⟨1806, 1807, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_13 :
    top_0b_boxOk 6 ⟨1807, 1808, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_14 :
    top_0b_boxOk 6 ⟨1808, 1809, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_15 :
    top_0b_boxOk 6 ⟨1809, 1811, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_16 :
    top_0b_boxOk 6 ⟨1811, 1813, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_17 :
    top_0b_boxOk 6 ⟨1813, 1815, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_18 :
    top_0b_boxOk 6 ⟨1815, 1817, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_19 :
    top_0b_boxOk 6 ⟨1817, 1819, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_20 :
    top_0b_boxOk 6 ⟨1819, 1821, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_21 :
    top_0b_boxOk 6 ⟨1821, 1823, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_22 :
    top_0b_boxOk 6 ⟨1823, 1827, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_23 :
    top_0b_boxOk 6 ⟨1827, 1831, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_24 :
    top_0b_boxOk 6 ⟨1831, 1835, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_25 :
    top_0b_boxOk 6 ⟨1835, 1839, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_26 :
    top_0b_boxOk 6 ⟨1839, 1843, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_27 :
    top_0b_boxOk 6 ⟨1843, 1847, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_28 :
    top_0b_boxOk 6 ⟨1847, 1851, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_29 :
    top_0b_boxOk 6 ⟨1851, 1855, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_30 :
    top_0b_boxOk 6 ⟨1855, 1859, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_31 :
    top_0b_boxOk 6 ⟨1859, 1863, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_32 :
    top_0b_boxOk 6 ⟨1863, 1871, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_33 :
    top_0b_boxOk 6 ⟨1871, 1879, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_34 :
    top_0b_boxOk 6 ⟨1879, 1887, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_35 :
    top_0b_boxOk 6 ⟨1887, 1895, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_36 :
    top_0b_boxOk 6 ⟨1895, 1903, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_37 :
    top_0b_boxOk 6 ⟨1903, 1911, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_38 :
    top_0b_boxOk 6 ⟨1911, 1919, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_39 :
    top_0b_boxOk 6 ⟨1919, 1927, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_40 :
    top_0b_boxOk 6 ⟨1927, 1935, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_41 :
    top_0b_boxOk 6 ⟨1935, 1943, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_42 :
    top_0b_boxOk 6 ⟨1943, 1951, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_43 :
    top_0b_boxOk 6 ⟨1951, 1959, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_44 :
    top_0b_boxOk 6 ⟨1959, 1967, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_45 :
    top_0b_boxOk 6 ⟨1967, 1975, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_46 :
    top_0b_boxOk 6 ⟨1975, 1983, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_47 :
    top_0b_boxOk 6 ⟨1983, 1991, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_48 :
    top_0b_boxOk 6 ⟨1991, 1999, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_49 :
    top_0b_boxOk 6 ⟨1999, 2007, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_50 :
    top_0b_boxOk 6 ⟨2007, 2015, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_51 :
    top_0b_boxOk 6 ⟨2015, 2023, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_52 :
    top_0b_boxOk 6 ⟨2023, 2031, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_53 :
    top_0b_boxOk 6 ⟨2031, 2039, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_54 :
    top_0b_boxOk 6 ⟨2039, 2047, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_55 :
    top_0b_boxOk 6 ⟨2047, 2055, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_56 :
    top_0b_boxOk 6 ⟨2055, 2063, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_57 :
    top_0b_boxOk 6 ⟨2063, 2071, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_58 :
    top_0b_boxOk 6 ⟨2071, 2079, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_59 :
    top_0b_boxOk 6 ⟨2079, 2087, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_60 :
    top_0b_boxOk 6 ⟨2087, 2095, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_61 :
    top_0b_boxOk 6 ⟨2095, 2103, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_62 :
    top_0b_boxOk 6 ⟨2103, 2111, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_63 :
    top_0b_boxOk 6 ⟨2111, 2119, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_64 :
    top_0b_boxOk 6 ⟨2119, 2127, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_65 :
    top_0b_boxOk 6 ⟨2127, 2135, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_66 :
    top_0b_boxOk 6 ⟨2135, 2143, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_67 :
    top_0b_boxOk 6 ⟨2143, 2151, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_68 :
    top_0b_boxOk 6 ⟨2151, 2159, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_69 :
    top_0b_boxOk 6 ⟨2159, 2167, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_70 :
    top_0b_boxOk 6 ⟨2167, 2175, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_71 :
    top_0b_boxOk 6 ⟨2175, 2183, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_72 :
    top_0b_boxOk 6 ⟨2183, 2191, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_73 :
    top_0b_boxOk 6 ⟨2191, 2199, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_74 :
    top_0b_boxOk 6 ⟨2199, 2207, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_75 :
    top_0b_boxOk 6 ⟨2207, 2215, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_76 :
    top_0b_boxOk 6 ⟨2215, 2223, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_77 :
    top_0b_boxOk 6 ⟨2223, 2231, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_78 :
    top_0b_boxOk 6 ⟨2231, 2239, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_79 :
    top_0b_boxOk 6 ⟨2239, 2247, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_80 :
    top_0b_boxOk 6 ⟨2247, 2255, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_81 :
    top_0b_boxOk 6 ⟨2255, 2263, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_82 :
    top_0b_boxOk 6 ⟨2263, 2271, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_83 :
    top_0b_boxOk 6 ⟨2271, 2279, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_84 :
    top_0b_boxOk 6 ⟨2279, 2287, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_85 :
    top_0b_boxOk 6 ⟨2287, 2295, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_86 :
    top_0b_boxOk 6 ⟨2295, 2303, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_87 :
    top_0b_boxOk 6 ⟨2303, 2311, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_88 :
    top_0b_boxOk 6 ⟨2311, 2319, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_89 :
    top_0b_boxOk 6 ⟨2319, 2327, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_90 :
    top_0b_boxOk 6 ⟨2327, 2335, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_91 :
    top_0b_boxOk 6 ⟨2335, 2343, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_92 :
    top_0b_boxOk 6 ⟨2343, 2351, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_93 :
    top_0b_boxOk 6 ⟨2351, 2359, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_94 :
    top_0b_boxOk 6 ⟨2359, 2367, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_95 :
    top_0b_boxOk 6 ⟨2367, 2375, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_96 :
    top_0b_boxOk 6 ⟨2375, 2379, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_97 :
    top_0b_boxOk 6 ⟨2379, 2383, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_98 :
    top_0b_boxOk 6 ⟨2383, 2387, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_99 :
    top_0b_boxOk 6 ⟨2387, 2391, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_100 :
    top_0b_boxOk 6 ⟨2391, 2395, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_101 :
    top_0b_boxOk 6 ⟨2395, 2399, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_102 :
    top_0b_boxOk 6 ⟨2399, 2403, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_103 :
    top_0b_boxOk 6 ⟨2403, 2407, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_104 :
    top_0b_boxOk 6 ⟨2407, 2411, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_105 :
    top_0b_boxOk 6 ⟨2411, 2415, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_106 :
    top_0b_boxOk 6 ⟨2415, 2419, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_107 :
    top_0b_boxOk 6 ⟨2419, 2423, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_108 :
    top_0b_boxOk 6 ⟨2423, 2427, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_109 :
    top_0b_boxOk 6 ⟨2427, 2431, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_110 :
    top_0b_boxOk 6 ⟨2431, 2435, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_111 :
    top_0b_boxOk 6 ⟨2435, 2439, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_112 :
    top_0b_boxOk 6 ⟨2439, 2443, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_113 :
    top_0b_boxOk 6 ⟨2443, 2447, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_114 :
    top_0b_boxOk 6 ⟨2447, 2451, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_115 :
    top_0b_boxOk 6 ⟨2451, 2455, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_116 :
    top_0b_boxOk 6 ⟨2455, 2459, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_117 :
    top_0b_boxOk 6 ⟨2459, 2463, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_118 :
    top_0b_boxOk 6 ⟨2463, 2467, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_119 :
    top_0b_boxOk 6 ⟨2467, 2471, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_120 :
    top_0b_boxOk 6 ⟨2471, 2475, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_121 :
    top_0b_boxOk 6 ⟨2475, 2479, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_122 :
    top_0b_boxOk 6 ⟨2479, 2483, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_123 :
    top_0b_boxOk 6 ⟨2483, 2487, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_124 :
    top_0b_boxOk 6 ⟨2487, 2491, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_125 :
    top_0b_boxOk 6 ⟨2491, 2495, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_126 :
    top_0b_boxOk 6 ⟨2495, 2499, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_127 :
    top_0b_boxOk 6 ⟨2499, 2507, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_128 :
    top_0b_boxOk 6 ⟨2507, 2515, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_129 :
    top_0b_boxOk 6 ⟨2515, 2523, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_130 :
    top_0b_boxOk 6 ⟨2523, 2531, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_131 :
    top_0b_boxOk 6 ⟨2531, 2539, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_132 :
    top_0b_boxOk 6 ⟨2539, 2547, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_133 :
    top_0b_boxOk 6 ⟨2547, 2555, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_134 :
    top_0b_boxOk 6 ⟨2555, 2563, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_135 :
    top_0b_boxOk 6 ⟨2563, 2571, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_136 :
    top_0b_boxOk 6 ⟨2571, 2579, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_137 :
    top_0b_boxOk 6 ⟨2579, 2587, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_138 :
    top_0b_boxOk 6 ⟨2587, 2595, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_139 :
    top_0b_boxOk 6 ⟨2595, 2603, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_140 :
    top_0b_boxOk 6 ⟨2603, 2611, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_141 :
    top_0b_boxOk 6 ⟨2611, 2627, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_142 :
    top_0b_boxOk 6 ⟨2627, 2643, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_143 :
    top_0b_boxOk 6 ⟨2643, 2659, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_144 :
    top_0b_boxOk 6 ⟨2659, 2675, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_145 :
    top_0b_boxOk 6 ⟨2675, 2691, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_146 :
    top_0b_boxOk 6 ⟨2691, 2707, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_147 :
    top_0b_boxOk 6 ⟨2707, 2723, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_148 :
    top_0b_boxOk 6 ⟨2723, 2739, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_149 :
    top_0b_boxOk 6 ⟨2739, 2755, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_150 :
    top_0b_boxOk 6 ⟨2755, 2771, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_151 :
    top_0b_boxOk 6 ⟨2771, 2787, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_152 :
    top_0b_boxOk 6 ⟨2787, 2803, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_153 :
    top_0b_boxOk 6 ⟨2803, 2819, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_154 :
    top_0b_boxOk 6 ⟨2819, 2835, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_155 :
    top_0b_boxOk 6 ⟨2835, 2867, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_156 :
    top_0b_boxOk 6 ⟨2867, 2899, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_157 :
    top_0b_boxOk 6 ⟨2899, 2931, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_158 :
    top_0b_boxOk 6 ⟨2931, 2963, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_159 :
    top_0b_boxOk 6 ⟨2963, 2995, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_160 :
    top_0b_boxOk 6 ⟨2995, 3027, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_161 :
    top_0b_boxOk 6 ⟨3027, 3059, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_162 :
    top_0b_boxOk 6 ⟨3059, 3091, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_163 :
    top_0b_boxOk 6 ⟨3091, 3123, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_164 :
    top_0b_boxOk 6 ⟨3123, 3155, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_165 :
    top_0b_boxOk 6 ⟨3155, 3187, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_166 :
    top_0b_boxOk 6 ⟨3187, 3219, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_167 :
    top_0b_boxOk 6 ⟨3219, 3251, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_168 :
    top_0b_boxOk 6 ⟨3251, 3283, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_169 :
    top_0b_boxOk 6 ⟨3283, 3315, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_170 :
    top_0b_boxOk 6 ⟨3315, 3379, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_171 :
    top_0b_boxOk 6 ⟨3379, 3443, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_172 :
    top_0b_boxOk 6 ⟨3443, 3507, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_173 :
    top_0b_boxOk 6 ⟨3507, 3571, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_174 :
    top_0b_boxOk 6 ⟨3571, 3635, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_175 :
    top_0b_boxOk 6 ⟨3635, 3699, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_176 :
    top_0b_boxOk 6 ⟨3699, 3763, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_177 :
    top_0b_boxOk 6 ⟨3763, 3827, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_178 :
    top_0b_boxOk 6 ⟨3827, 3891, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_179 :
    top_0b_boxOk 6 ⟨3891, 3955, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_180 :
    top_0b_boxOk 6 ⟨3955, 4019, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_181 :
    top_0b_boxOk 6 ⟨4019, 4083, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_182 :
    top_0b_boxOk 6 ⟨4083, 4147, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_183 :
    top_0b_boxOk 6 ⟨4147, 4211, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_184 :
    top_0b_boxOk 6 ⟨4211, 4275, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_185 :
    top_0b_boxOk 6 ⟨4275, 4403, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_186 :
    top_0b_boxOk 6 ⟨4403, 4531, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_187 :
    top_0b_boxOk 6 ⟨4531, 4659, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_188 :
    top_0b_boxOk 6 ⟨4659, 4787, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_189 :
    top_0b_boxOk 6 ⟨4787, 4915, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_190 :
    top_0b_boxOk 6 ⟨4915, 5043, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_191 :
    top_0b_boxOk 6 ⟨5043, 5171, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_192 :
    top_0b_boxOk 6 ⟨5171, 5299, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_193 :
    top_0b_boxOk 6 ⟨5299, 5427, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_194 :
    top_0b_boxOk 6 ⟨5427, 5555, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_195 :
    top_0b_boxOk 6 ⟨5555, 5683, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_196 :
    top_0b_boxOk 6 ⟨5683, 5811, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_197 :
    top_0b_boxOk 6 ⟨5811, 5939, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_198 :
    top_0b_boxOk 6 ⟨5939, 6195, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_199 :
    top_0b_boxOk 6 ⟨6195, 6451, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_200 :
    top_0b_boxOk 6 ⟨6451, 6707, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_201 :
    top_0b_boxOk 6 ⟨6707, 6963, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_202 :
    top_0b_boxOk 6 ⟨6963, 7219, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_203 :
    top_0b_boxOk 6 ⟨7219, 7475, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_204 :
    top_0b_boxOk 6 ⟨7475, 7731, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_205 :
    top_0b_boxOk 6 ⟨7731, 7987, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_206 :
    top_0b_boxOk 6 ⟨7987, 8243, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_207 :
    top_0b_boxOk 6 ⟨8243, 8499, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_208 :
    top_0b_boxOk 6 ⟨8499, 8755, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_209 :
    top_0b_boxOk 6 ⟨8755, 9011, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_210 :
    top_0b_boxOk 6 ⟨9011, 9267, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_211 :
    top_0b_boxOk 6 ⟨9267, 9779, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_212 :
    top_0b_boxOk 6 ⟨9779, 10291, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_213 :
    top_0b_boxOk 6 ⟨10291, 10803, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_214 :
    top_0b_boxOk 6 ⟨10803, 11315, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_215 :
    top_0b_boxOk 6 ⟨11315, 11827, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_216 :
    top_0b_boxOk 6 ⟨11827, 12339, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_217 :
    top_0b_boxOk 6 ⟨12339, 12851, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_218 :
    top_0b_boxOk 6 ⟨12851, 13363, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_219 :
    top_0b_boxOk 6 ⟨13363, 13875, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_220 :
    top_0b_boxOk 6 ⟨13875, 14387, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_221 :
    top_0b_boxOk 6 ⟨28774, 29747, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_222 :
    top_0b_boxOk 6 ⟨29747, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      6 60 1
      2087 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      6 60 1
      7 1 (top_0b_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_59 <|
  hr
private theorem top_0b_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      6 60 1
      2471 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      6 60 1
      2087 256 (top_0b_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_119 <|
  hr
private theorem top_0b_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      6 60 1
      3955 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      6 60 1
      2471 256 (top_0b_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_179 <|
  hr
private theorem top_0b_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      6 60 1
      3955 256 top_0b_sp6_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp6_222 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_0b_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      6 60 1
      7 1 top_0b_sp6_boxes = true :=
  top_0b_sp6_ok_s0 <|
  top_0b_sp6_ok_s1 <|
  top_0b_sp6_ok_s2 <|
  top_0b_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
