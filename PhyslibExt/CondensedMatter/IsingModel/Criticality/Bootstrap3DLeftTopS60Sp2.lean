/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS60Core

/-!
# Single Spin Chunk 2 for `[0.51500, 0.51530] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS60` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS60_sp6_0 :
    ltS60_boxOk 6 ⟨896, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_1 :
    ltS60_boxOk 6 ⟨897, 898, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_2 :
    ltS60_boxOk 6 ⟨1796, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_3 :
    ltS60_boxOk 6 ⟨1797, 1798, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_4 :
    ltS60_boxOk 6 ⟨1798, 1799, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_5 :
    ltS60_boxOk 6 ⟨1799, 1800, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_6 :
    ltS60_boxOk 6 ⟨1800, 1801, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_7 :
    ltS60_boxOk 6 ⟨1801, 1802, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_8 :
    ltS60_boxOk 6 ⟨1802, 1803, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_9 :
    ltS60_boxOk 6 ⟨1803, 1804, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_10 :
    ltS60_boxOk 6 ⟨1804, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_11 :
    ltS60_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_12 :
    ltS60_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_13 :
    ltS60_boxOk 6 ⟨1807, 1809, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_14 :
    ltS60_boxOk 6 ⟨1809, 1811, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_15 :
    ltS60_boxOk 6 ⟨1811, 1813, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_16 :
    ltS60_boxOk 6 ⟨1813, 1815, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_17 :
    ltS60_boxOk 6 ⟨1815, 1817, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_18 :
    ltS60_boxOk 6 ⟨1817, 1819, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_19 :
    ltS60_boxOk 6 ⟨1819, 1821, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_20 :
    ltS60_boxOk 6 ⟨1821, 1823, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_21 :
    ltS60_boxOk 6 ⟨1823, 1825, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_22 :
    ltS60_boxOk 6 ⟨1825, 1829, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_23 :
    ltS60_boxOk 6 ⟨1829, 1833, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_24 :
    ltS60_boxOk 6 ⟨1833, 1837, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_25 :
    ltS60_boxOk 6 ⟨1837, 1841, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_26 :
    ltS60_boxOk 6 ⟨1841, 1845, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_27 :
    ltS60_boxOk 6 ⟨1845, 1849, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_28 :
    ltS60_boxOk 6 ⟨1849, 1853, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_29 :
    ltS60_boxOk 6 ⟨1853, 1857, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_30 :
    ltS60_boxOk 6 ⟨1857, 1861, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_31 :
    ltS60_boxOk 6 ⟨1861, 1865, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_32 :
    ltS60_boxOk 6 ⟨1865, 1869, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_33 :
    ltS60_boxOk 6 ⟨1869, 1873, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_34 :
    ltS60_boxOk 6 ⟨1873, 1877, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_35 :
    ltS60_boxOk 6 ⟨1877, 1885, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_36 :
    ltS60_boxOk 6 ⟨1885, 1893, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_37 :
    ltS60_boxOk 6 ⟨1893, 1901, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_38 :
    ltS60_boxOk 6 ⟨1901, 1909, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_39 :
    ltS60_boxOk 6 ⟨1909, 1917, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_40 :
    ltS60_boxOk 6 ⟨1917, 1925, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_41 :
    ltS60_boxOk 6 ⟨1925, 1933, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_42 :
    ltS60_boxOk 6 ⟨1933, 1941, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_43 :
    ltS60_boxOk 6 ⟨1941, 1949, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_44 :
    ltS60_boxOk 6 ⟨1949, 1957, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_45 :
    ltS60_boxOk 6 ⟨1957, 1965, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_46 :
    ltS60_boxOk 6 ⟨1965, 1973, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_47 :
    ltS60_boxOk 6 ⟨1973, 1981, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_48 :
    ltS60_boxOk 6 ⟨1981, 1989, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_49 :
    ltS60_boxOk 6 ⟨1989, 1997, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_50 :
    ltS60_boxOk 6 ⟨1997, 2005, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_51 :
    ltS60_boxOk 6 ⟨2005, 2013, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_52 :
    ltS60_boxOk 6 ⟨2013, 2021, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_53 :
    ltS60_boxOk 6 ⟨2021, 2029, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_54 :
    ltS60_boxOk 6 ⟨2029, 2037, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_55 :
    ltS60_boxOk 6 ⟨2037, 2045, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_56 :
    ltS60_boxOk 6 ⟨2045, 2053, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_57 :
    ltS60_boxOk 6 ⟨2053, 2061, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_58 :
    ltS60_boxOk 6 ⟨2061, 2069, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_59 :
    ltS60_boxOk 6 ⟨2069, 2077, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_60 :
    ltS60_boxOk 6 ⟨2077, 2085, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_61 :
    ltS60_boxOk 6 ⟨2085, 2093, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_62 :
    ltS60_boxOk 6 ⟨2093, 2101, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_63 :
    ltS60_boxOk 6 ⟨2101, 2109, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_64 :
    ltS60_boxOk 6 ⟨2109, 2117, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_65 :
    ltS60_boxOk 6 ⟨2117, 2125, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_66 :
    ltS60_boxOk 6 ⟨2125, 2133, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_67 :
    ltS60_boxOk 6 ⟨2133, 2141, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_68 :
    ltS60_boxOk 6 ⟨2141, 2149, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_69 :
    ltS60_boxOk 6 ⟨2149, 2157, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_70 :
    ltS60_boxOk 6 ⟨2157, 2165, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_71 :
    ltS60_boxOk 6 ⟨2165, 2173, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_72 :
    ltS60_boxOk 6 ⟨2173, 2181, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_73 :
    ltS60_boxOk 6 ⟨2181, 2189, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_74 :
    ltS60_boxOk 6 ⟨2189, 2197, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_75 :
    ltS60_boxOk 6 ⟨2197, 2205, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_76 :
    ltS60_boxOk 6 ⟨2205, 2213, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_77 :
    ltS60_boxOk 6 ⟨2213, 2221, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_78 :
    ltS60_boxOk 6 ⟨2221, 2229, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_79 :
    ltS60_boxOk 6 ⟨2229, 2237, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_80 :
    ltS60_boxOk 6 ⟨2237, 2245, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_81 :
    ltS60_boxOk 6 ⟨2245, 2253, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_82 :
    ltS60_boxOk 6 ⟨2253, 2261, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_83 :
    ltS60_boxOk 6 ⟨2261, 2269, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_84 :
    ltS60_boxOk 6 ⟨2269, 2277, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_85 :
    ltS60_boxOk 6 ⟨2277, 2285, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_86 :
    ltS60_boxOk 6 ⟨2285, 2293, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_87 :
    ltS60_boxOk 6 ⟨2293, 2301, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_88 :
    ltS60_boxOk 6 ⟨2301, 2309, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_89 :
    ltS60_boxOk 6 ⟨2309, 2317, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_90 :
    ltS60_boxOk 6 ⟨2317, 2325, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_91 :
    ltS60_boxOk 6 ⟨2325, 2333, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_92 :
    ltS60_boxOk 6 ⟨2333, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_93 :
    ltS60_boxOk 6 ⟨2341, 2349, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_94 :
    ltS60_boxOk 6 ⟨2349, 2357, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_95 :
    ltS60_boxOk 6 ⟨2357, 2365, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_96 :
    ltS60_boxOk 6 ⟨2365, 2373, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_97 :
    ltS60_boxOk 6 ⟨2373, 2381, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_98 :
    ltS60_boxOk 6 ⟨2381, 2389, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_99 :
    ltS60_boxOk 6 ⟨2389, 2397, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_100 :
    ltS60_boxOk 6 ⟨2397, 2405, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_101 :
    ltS60_boxOk 6 ⟨2405, 2413, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_102 :
    ltS60_boxOk 6 ⟨2413, 2417, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_103 :
    ltS60_boxOk 6 ⟨2417, 2421, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_104 :
    ltS60_boxOk 6 ⟨2421, 2425, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_105 :
    ltS60_boxOk 6 ⟨2425, 2429, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_106 :
    ltS60_boxOk 6 ⟨2429, 2433, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_107 :
    ltS60_boxOk 6 ⟨2433, 2437, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_108 :
    ltS60_boxOk 6 ⟨2437, 2441, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_109 :
    ltS60_boxOk 6 ⟨2441, 2445, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_110 :
    ltS60_boxOk 6 ⟨2445, 2449, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_111 :
    ltS60_boxOk 6 ⟨2449, 2453, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_112 :
    ltS60_boxOk 6 ⟨2453, 2457, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_113 :
    ltS60_boxOk 6 ⟨2457, 2461, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_114 :
    ltS60_boxOk 6 ⟨2461, 2465, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_115 :
    ltS60_boxOk 6 ⟨2465, 2469, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_116 :
    ltS60_boxOk 6 ⟨2469, 2473, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_117 :
    ltS60_boxOk 6 ⟨2473, 2477, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_118 :
    ltS60_boxOk 6 ⟨2477, 2481, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_119 :
    ltS60_boxOk 6 ⟨2481, 2485, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_120 :
    ltS60_boxOk 6 ⟨2485, 2489, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_121 :
    ltS60_boxOk 6 ⟨2489, 2493, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_122 :
    ltS60_boxOk 6 ⟨2493, 2497, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_123 :
    ltS60_boxOk 6 ⟨2497, 2501, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_124 :
    ltS60_boxOk 6 ⟨2501, 2505, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_125 :
    ltS60_boxOk 6 ⟨2505, 2509, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_126 :
    ltS60_boxOk 6 ⟨2509, 2513, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_127 :
    ltS60_boxOk 6 ⟨2513, 2517, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_128 :
    ltS60_boxOk 6 ⟨2517, 2521, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_129 :
    ltS60_boxOk 6 ⟨2521, 2525, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_130 :
    ltS60_boxOk 6 ⟨2525, 2529, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_131 :
    ltS60_boxOk 6 ⟨2529, 2533, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_132 :
    ltS60_boxOk 6 ⟨2533, 2537, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_133 :
    ltS60_boxOk 6 ⟨2537, 2541, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_134 :
    ltS60_boxOk 6 ⟨2541, 2545, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_135 :
    ltS60_boxOk 6 ⟨2545, 2549, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_136 :
    ltS60_boxOk 6 ⟨2549, 2553, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_137 :
    ltS60_boxOk 6 ⟨2553, 2557, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_138 :
    ltS60_boxOk 6 ⟨2557, 2561, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_139 :
    ltS60_boxOk 6 ⟨2561, 2565, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_140 :
    ltS60_boxOk 6 ⟨2565, 2569, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_141 :
    ltS60_boxOk 6 ⟨2569, 2577, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_142 :
    ltS60_boxOk 6 ⟨2577, 2585, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_143 :
    ltS60_boxOk 6 ⟨2585, 2593, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_144 :
    ltS60_boxOk 6 ⟨2593, 2601, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_145 :
    ltS60_boxOk 6 ⟨2601, 2609, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_146 :
    ltS60_boxOk 6 ⟨2609, 2617, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_147 :
    ltS60_boxOk 6 ⟨2617, 2625, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_148 :
    ltS60_boxOk 6 ⟨2625, 2633, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_149 :
    ltS60_boxOk 6 ⟨2633, 2641, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_150 :
    ltS60_boxOk 6 ⟨2641, 2649, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_151 :
    ltS60_boxOk 6 ⟨2649, 2657, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_152 :
    ltS60_boxOk 6 ⟨2657, 2665, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_153 :
    ltS60_boxOk 6 ⟨2665, 2673, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_154 :
    ltS60_boxOk 6 ⟨2673, 2681, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_155 :
    ltS60_boxOk 6 ⟨2681, 2689, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_156 :
    ltS60_boxOk 6 ⟨2689, 2697, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_157 :
    ltS60_boxOk 6 ⟨2697, 2713, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_158 :
    ltS60_boxOk 6 ⟨2713, 2729, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_159 :
    ltS60_boxOk 6 ⟨2729, 2745, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_160 :
    ltS60_boxOk 6 ⟨2745, 2761, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_161 :
    ltS60_boxOk 6 ⟨2761, 2777, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_162 :
    ltS60_boxOk 6 ⟨2777, 2793, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_163 :
    ltS60_boxOk 6 ⟨2793, 2809, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_164 :
    ltS60_boxOk 6 ⟨2809, 2825, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_165 :
    ltS60_boxOk 6 ⟨2825, 2841, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_166 :
    ltS60_boxOk 6 ⟨2841, 2857, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_167 :
    ltS60_boxOk 6 ⟨2857, 2873, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_168 :
    ltS60_boxOk 6 ⟨2873, 2889, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_169 :
    ltS60_boxOk 6 ⟨2889, 2905, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_170 :
    ltS60_boxOk 6 ⟨2905, 2921, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_171 :
    ltS60_boxOk 6 ⟨2921, 2937, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_172 :
    ltS60_boxOk 6 ⟨2937, 2953, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_173 :
    ltS60_boxOk 6 ⟨2953, 2969, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_174 :
    ltS60_boxOk 6 ⟨2969, 3001, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_175 :
    ltS60_boxOk 6 ⟨3001, 3033, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_176 :
    ltS60_boxOk 6 ⟨3033, 3065, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_177 :
    ltS60_boxOk 6 ⟨3065, 3097, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_178 :
    ltS60_boxOk 6 ⟨3097, 3129, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_179 :
    ltS60_boxOk 6 ⟨3129, 3161, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_180 :
    ltS60_boxOk 6 ⟨3161, 3193, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_181 :
    ltS60_boxOk 6 ⟨3193, 3225, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_182 :
    ltS60_boxOk 6 ⟨3225, 3257, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_183 :
    ltS60_boxOk 6 ⟨3257, 3289, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_184 :
    ltS60_boxOk 6 ⟨3289, 3321, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_185 :
    ltS60_boxOk 6 ⟨3321, 3353, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_186 :
    ltS60_boxOk 6 ⟨3353, 3385, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_187 :
    ltS60_boxOk 6 ⟨3385, 3417, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_188 :
    ltS60_boxOk 6 ⟨3417, 3449, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_189 :
    ltS60_boxOk 6 ⟨3449, 3481, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_190 :
    ltS60_boxOk 6 ⟨3481, 3513, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_191 :
    ltS60_boxOk 6 ⟨3513, 3577, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_192 :
    ltS60_boxOk 6 ⟨3577, 3641, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_193 :
    ltS60_boxOk 6 ⟨3641, 3705, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_194 :
    ltS60_boxOk 6 ⟨3705, 3769, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_195 :
    ltS60_boxOk 6 ⟨3769, 3833, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_196 :
    ltS60_boxOk 6 ⟨3833, 3897, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_197 :
    ltS60_boxOk 6 ⟨3897, 3961, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_198 :
    ltS60_boxOk 6 ⟨3961, 4025, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_199 :
    ltS60_boxOk 6 ⟨4025, 4089, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_200 :
    ltS60_boxOk 6 ⟨4089, 4153, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_201 :
    ltS60_boxOk 6 ⟨4153, 4217, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_202 :
    ltS60_boxOk 6 ⟨4217, 4281, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_203 :
    ltS60_boxOk 6 ⟨4281, 4345, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_204 :
    ltS60_boxOk 6 ⟨4345, 4409, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_205 :
    ltS60_boxOk 6 ⟨4409, 4473, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_206 :
    ltS60_boxOk 6 ⟨4473, 4537, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_207 :
    ltS60_boxOk 6 ⟨4537, 4665, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_208 :
    ltS60_boxOk 6 ⟨4665, 4793, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_209 :
    ltS60_boxOk 6 ⟨4793, 4921, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_210 :
    ltS60_boxOk 6 ⟨4921, 5049, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_211 :
    ltS60_boxOk 6 ⟨5049, 5177, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_212 :
    ltS60_boxOk 6 ⟨5177, 5305, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_213 :
    ltS60_boxOk 6 ⟨5305, 5433, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_214 :
    ltS60_boxOk 6 ⟨5433, 5561, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_215 :
    ltS60_boxOk 6 ⟨5561, 5689, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_216 :
    ltS60_boxOk 6 ⟨5689, 5817, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_217 :
    ltS60_boxOk 6 ⟨5817, 5945, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_218 :
    ltS60_boxOk 6 ⟨5945, 6073, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_219 :
    ltS60_boxOk 6 ⟨6073, 6201, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_220 :
    ltS60_boxOk 6 ⟨6201, 6329, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_221 :
    ltS60_boxOk 6 ⟨6329, 6457, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_222 :
    ltS60_boxOk 6 ⟨6457, 6713, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_223 :
    ltS60_boxOk 6 ⟨6713, 6969, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_224 :
    ltS60_boxOk 6 ⟨6969, 7225, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_225 :
    ltS60_boxOk 6 ⟨7225, 7481, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_226 :
    ltS60_boxOk 6 ⟨7481, 7737, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_227 :
    ltS60_boxOk 6 ⟨7737, 7993, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_228 :
    ltS60_boxOk 6 ⟨7993, 8249, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_229 :
    ltS60_boxOk 6 ⟨8249, 8505, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_230 :
    ltS60_boxOk 6 ⟨8505, 8761, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_231 :
    ltS60_boxOk 6 ⟨8761, 9017, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_232 :
    ltS60_boxOk 6 ⟨9017, 9273, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_233 :
    ltS60_boxOk 6 ⟨9273, 9529, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_234 :
    ltS60_boxOk 6 ⟨9529, 9785, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_235 :
    ltS60_boxOk 6 ⟨9785, 10041, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_236 :
    ltS60_boxOk 6 ⟨10041, 10553, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_237 :
    ltS60_boxOk 6 ⟨10553, 11065, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_238 :
    ltS60_boxOk 6 ⟨11065, 11577, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_239 :
    ltS60_boxOk 6 ⟨11577, 12089, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_240 :
    ltS60_boxOk 6 ⟨12089, 12601, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_241 :
    ltS60_boxOk 6 ⟨12601, 13113, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_242 :
    ltS60_boxOk 6 ⟨13113, 13625, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_243 :
    ltS60_boxOk 6 ⟨13625, 14137, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_244 :
    ltS60_boxOk 6 ⟨14137, 14649, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_245 :
    ltS60_boxOk 6 ⟨14649, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp6_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      6 60 1
      2077 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      6 60 1
      7 1 (ltS60_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_59 <|
  hr
private theorem ltS60_sp6_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      6 60 1
      2485 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      6 60 1
      2077 256 (ltS60_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_119 <|
  hr
private theorem ltS60_sp6_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      6 60 1
      3161 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      6 60 1
      2485 256 (ltS60_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_179 <|
  hr
private theorem ltS60_sp6_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      6 60 1
      12089 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      6 60 1
      3161 256 (ltS60_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_239 <|
  hr
private theorem ltS60_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      6 60 1
      12089 256 ltS60_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp6_245 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS60_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      6 60 1
      7 1 ltS60_sp6_boxes = true :=
  ltS60_sp6_ok_s0 <|
  ltS60_sp6_ok_s1 <|
  ltS60_sp6_ok_s2 <|
  ltS60_sp6_ok_s3 <|
  ltS60_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
