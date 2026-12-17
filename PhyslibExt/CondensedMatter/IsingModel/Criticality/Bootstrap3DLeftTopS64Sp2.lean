/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Core

/-!
# Single Spin Chunk 2 for `[0.51620, 0.51650] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS64` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS64_sp6_0 :
    ltS64_boxOk 6 ⟨896, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_1 :
    ltS64_boxOk 6 ⟨1794, 1795, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_2 :
    ltS64_boxOk 6 ⟨1795, 1796, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_3 :
    ltS64_boxOk 6 ⟨1796, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_4 :
    ltS64_boxOk 6 ⟨1797, 1798, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_5 :
    ltS64_boxOk 6 ⟨1798, 1799, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_6 :
    ltS64_boxOk 6 ⟨1799, 1800, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_7 :
    ltS64_boxOk 6 ⟨1800, 1801, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_8 :
    ltS64_boxOk 6 ⟨1801, 1802, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_9 :
    ltS64_boxOk 6 ⟨1802, 1803, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_10 :
    ltS64_boxOk 6 ⟨1803, 1804, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_11 :
    ltS64_boxOk 6 ⟨1804, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_12 :
    ltS64_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_13 :
    ltS64_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_14 :
    ltS64_boxOk 6 ⟨1807, 1808, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_15 :
    ltS64_boxOk 6 ⟨1808, 1809, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_16 :
    ltS64_boxOk 6 ⟨1809, 1811, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_17 :
    ltS64_boxOk 6 ⟨1811, 1813, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_18 :
    ltS64_boxOk 6 ⟨1813, 1815, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_19 :
    ltS64_boxOk 6 ⟨1815, 1817, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_20 :
    ltS64_boxOk 6 ⟨1817, 1819, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_21 :
    ltS64_boxOk 6 ⟨1819, 1821, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_22 :
    ltS64_boxOk 6 ⟨1821, 1823, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_23 :
    ltS64_boxOk 6 ⟨1823, 1825, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_24 :
    ltS64_boxOk 6 ⟨1825, 1829, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_25 :
    ltS64_boxOk 6 ⟨1829, 1833, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_26 :
    ltS64_boxOk 6 ⟨1833, 1837, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_27 :
    ltS64_boxOk 6 ⟨1837, 1841, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_28 :
    ltS64_boxOk 6 ⟨1841, 1845, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_29 :
    ltS64_boxOk 6 ⟨1845, 1849, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_30 :
    ltS64_boxOk 6 ⟨1849, 1853, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_31 :
    ltS64_boxOk 6 ⟨1853, 1857, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_32 :
    ltS64_boxOk 6 ⟨1857, 1861, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_33 :
    ltS64_boxOk 6 ⟨1861, 1865, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_34 :
    ltS64_boxOk 6 ⟨1865, 1869, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_35 :
    ltS64_boxOk 6 ⟨1869, 1873, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_36 :
    ltS64_boxOk 6 ⟨1873, 1877, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_37 :
    ltS64_boxOk 6 ⟨1877, 1885, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_38 :
    ltS64_boxOk 6 ⟨1885, 1893, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_39 :
    ltS64_boxOk 6 ⟨1893, 1901, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_40 :
    ltS64_boxOk 6 ⟨1901, 1909, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_41 :
    ltS64_boxOk 6 ⟨1909, 1917, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_42 :
    ltS64_boxOk 6 ⟨1917, 1925, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_43 :
    ltS64_boxOk 6 ⟨1925, 1933, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_44 :
    ltS64_boxOk 6 ⟨1933, 1941, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_45 :
    ltS64_boxOk 6 ⟨1941, 1949, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_46 :
    ltS64_boxOk 6 ⟨1949, 1957, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_47 :
    ltS64_boxOk 6 ⟨1957, 1965, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_48 :
    ltS64_boxOk 6 ⟨1965, 1973, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_49 :
    ltS64_boxOk 6 ⟨1973, 1981, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_50 :
    ltS64_boxOk 6 ⟨1981, 1989, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_51 :
    ltS64_boxOk 6 ⟨1989, 1997, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_52 :
    ltS64_boxOk 6 ⟨1997, 2005, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_53 :
    ltS64_boxOk 6 ⟨2005, 2013, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_54 :
    ltS64_boxOk 6 ⟨2013, 2021, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_55 :
    ltS64_boxOk 6 ⟨2021, 2029, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_56 :
    ltS64_boxOk 6 ⟨2029, 2037, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_57 :
    ltS64_boxOk 6 ⟨2037, 2045, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_58 :
    ltS64_boxOk 6 ⟨2045, 2053, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_59 :
    ltS64_boxOk 6 ⟨2053, 2061, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_60 :
    ltS64_boxOk 6 ⟨2061, 2069, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_61 :
    ltS64_boxOk 6 ⟨2069, 2077, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_62 :
    ltS64_boxOk 6 ⟨2077, 2085, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_63 :
    ltS64_boxOk 6 ⟨2085, 2093, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_64 :
    ltS64_boxOk 6 ⟨2093, 2101, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_65 :
    ltS64_boxOk 6 ⟨2101, 2109, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_66 :
    ltS64_boxOk 6 ⟨2109, 2117, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_67 :
    ltS64_boxOk 6 ⟨2117, 2125, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_68 :
    ltS64_boxOk 6 ⟨2125, 2133, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_69 :
    ltS64_boxOk 6 ⟨2133, 2141, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_70 :
    ltS64_boxOk 6 ⟨2141, 2149, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_71 :
    ltS64_boxOk 6 ⟨2149, 2157, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_72 :
    ltS64_boxOk 6 ⟨2157, 2165, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_73 :
    ltS64_boxOk 6 ⟨2165, 2173, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_74 :
    ltS64_boxOk 6 ⟨2173, 2181, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_75 :
    ltS64_boxOk 6 ⟨2181, 2189, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_76 :
    ltS64_boxOk 6 ⟨2189, 2197, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_77 :
    ltS64_boxOk 6 ⟨2197, 2205, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_78 :
    ltS64_boxOk 6 ⟨2205, 2213, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_79 :
    ltS64_boxOk 6 ⟨2213, 2221, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_80 :
    ltS64_boxOk 6 ⟨2221, 2229, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_81 :
    ltS64_boxOk 6 ⟨2229, 2237, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_82 :
    ltS64_boxOk 6 ⟨2237, 2245, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_83 :
    ltS64_boxOk 6 ⟨2245, 2253, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_84 :
    ltS64_boxOk 6 ⟨2253, 2261, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_85 :
    ltS64_boxOk 6 ⟨2261, 2269, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_86 :
    ltS64_boxOk 6 ⟨2269, 2277, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_87 :
    ltS64_boxOk 6 ⟨2277, 2285, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_88 :
    ltS64_boxOk 6 ⟨2285, 2293, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_89 :
    ltS64_boxOk 6 ⟨2293, 2301, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_90 :
    ltS64_boxOk 6 ⟨2301, 2309, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_91 :
    ltS64_boxOk 6 ⟨2309, 2317, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_92 :
    ltS64_boxOk 6 ⟨2317, 2325, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_93 :
    ltS64_boxOk 6 ⟨2325, 2333, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_94 :
    ltS64_boxOk 6 ⟨2333, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_95 :
    ltS64_boxOk 6 ⟨2341, 2349, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_96 :
    ltS64_boxOk 6 ⟨2349, 2357, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_97 :
    ltS64_boxOk 6 ⟨2357, 2365, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_98 :
    ltS64_boxOk 6 ⟨2365, 2373, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_99 :
    ltS64_boxOk 6 ⟨2373, 2381, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_100 :
    ltS64_boxOk 6 ⟨2381, 2389, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_101 :
    ltS64_boxOk 6 ⟨2389, 2397, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_102 :
    ltS64_boxOk 6 ⟨2397, 2405, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_103 :
    ltS64_boxOk 6 ⟨2405, 2409, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_104 :
    ltS64_boxOk 6 ⟨2409, 2413, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_105 :
    ltS64_boxOk 6 ⟨2413, 2417, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_106 :
    ltS64_boxOk 6 ⟨2417, 2421, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_107 :
    ltS64_boxOk 6 ⟨2421, 2425, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_108 :
    ltS64_boxOk 6 ⟨2425, 2429, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_109 :
    ltS64_boxOk 6 ⟨2429, 2433, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_110 :
    ltS64_boxOk 6 ⟨2433, 2437, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_111 :
    ltS64_boxOk 6 ⟨2437, 2441, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_112 :
    ltS64_boxOk 6 ⟨2441, 2445, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_113 :
    ltS64_boxOk 6 ⟨2445, 2449, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_114 :
    ltS64_boxOk 6 ⟨2449, 2453, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_115 :
    ltS64_boxOk 6 ⟨2453, 2457, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_116 :
    ltS64_boxOk 6 ⟨2457, 2461, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_117 :
    ltS64_boxOk 6 ⟨2461, 2465, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_118 :
    ltS64_boxOk 6 ⟨2465, 2469, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_119 :
    ltS64_boxOk 6 ⟨2469, 2473, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_120 :
    ltS64_boxOk 6 ⟨2473, 2477, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_121 :
    ltS64_boxOk 6 ⟨2477, 2481, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_122 :
    ltS64_boxOk 6 ⟨2481, 2483, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_123 :
    ltS64_boxOk 6 ⟨2483, 2485, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_124 :
    ltS64_boxOk 6 ⟨2485, 2487, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_125 :
    ltS64_boxOk 6 ⟨2487, 2489, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_126 :
    ltS64_boxOk 6 ⟨2489, 2491, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_127 :
    ltS64_boxOk 6 ⟨2491, 2493, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_128 :
    ltS64_boxOk 6 ⟨2493, 2495, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_129 :
    ltS64_boxOk 6 ⟨2495, 2497, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_130 :
    ltS64_boxOk 6 ⟨2497, 2499, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_131 :
    ltS64_boxOk 6 ⟨2499, 2501, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_132 :
    ltS64_boxOk 6 ⟨2501, 2503, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_133 :
    ltS64_boxOk 6 ⟨2503, 2505, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_134 :
    ltS64_boxOk 6 ⟨2505, 2507, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_135 :
    ltS64_boxOk 6 ⟨2507, 2509, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_136 :
    ltS64_boxOk 6 ⟨2509, 2511, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_137 :
    ltS64_boxOk 6 ⟨2511, 2513, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_138 :
    ltS64_boxOk 6 ⟨2513, 2515, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_139 :
    ltS64_boxOk 6 ⟨2515, 2519, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_140 :
    ltS64_boxOk 6 ⟨2519, 2523, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_141 :
    ltS64_boxOk 6 ⟨2523, 2527, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_142 :
    ltS64_boxOk 6 ⟨2527, 2531, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_143 :
    ltS64_boxOk 6 ⟨2531, 2535, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_144 :
    ltS64_boxOk 6 ⟨2535, 2539, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_145 :
    ltS64_boxOk 6 ⟨2539, 2543, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_146 :
    ltS64_boxOk 6 ⟨2543, 2547, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_147 :
    ltS64_boxOk 6 ⟨2547, 2551, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_148 :
    ltS64_boxOk 6 ⟨2551, 2555, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_149 :
    ltS64_boxOk 6 ⟨2555, 2559, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_150 :
    ltS64_boxOk 6 ⟨2559, 2563, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_151 :
    ltS64_boxOk 6 ⟨2563, 2567, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_152 :
    ltS64_boxOk 6 ⟨2567, 2571, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_153 :
    ltS64_boxOk 6 ⟨2571, 2575, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_154 :
    ltS64_boxOk 6 ⟨2575, 2583, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_155 :
    ltS64_boxOk 6 ⟨2583, 2591, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_156 :
    ltS64_boxOk 6 ⟨2591, 2599, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_157 :
    ltS64_boxOk 6 ⟨2599, 2607, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_158 :
    ltS64_boxOk 6 ⟨2607, 2615, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_159 :
    ltS64_boxOk 6 ⟨2615, 2623, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_160 :
    ltS64_boxOk 6 ⟨2623, 2631, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_161 :
    ltS64_boxOk 6 ⟨2631, 2639, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_162 :
    ltS64_boxOk 6 ⟨2639, 2647, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_163 :
    ltS64_boxOk 6 ⟨2647, 2655, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_164 :
    ltS64_boxOk 6 ⟨2655, 2663, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_165 :
    ltS64_boxOk 6 ⟨2663, 2671, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_166 :
    ltS64_boxOk 6 ⟨2671, 2679, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_167 :
    ltS64_boxOk 6 ⟨2679, 2687, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_168 :
    ltS64_boxOk 6 ⟨2687, 2695, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_169 :
    ltS64_boxOk 6 ⟨2695, 2703, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_170 :
    ltS64_boxOk 6 ⟨2703, 2719, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_171 :
    ltS64_boxOk 6 ⟨2719, 2735, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_172 :
    ltS64_boxOk 6 ⟨2735, 2751, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_173 :
    ltS64_boxOk 6 ⟨2751, 2767, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_174 :
    ltS64_boxOk 6 ⟨2767, 2783, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_175 :
    ltS64_boxOk 6 ⟨2783, 2799, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_176 :
    ltS64_boxOk 6 ⟨2799, 2815, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_177 :
    ltS64_boxOk 6 ⟨2815, 2831, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_178 :
    ltS64_boxOk 6 ⟨2831, 2847, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_179 :
    ltS64_boxOk 6 ⟨2847, 2863, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_180 :
    ltS64_boxOk 6 ⟨2863, 2879, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_181 :
    ltS64_boxOk 6 ⟨2879, 2895, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_182 :
    ltS64_boxOk 6 ⟨2895, 2911, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_183 :
    ltS64_boxOk 6 ⟨2911, 2927, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_184 :
    ltS64_boxOk 6 ⟨2927, 2943, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_185 :
    ltS64_boxOk 6 ⟨2943, 2959, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_186 :
    ltS64_boxOk 6 ⟨2959, 2975, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_187 :
    ltS64_boxOk 6 ⟨2975, 3007, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_188 :
    ltS64_boxOk 6 ⟨3007, 3039, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_189 :
    ltS64_boxOk 6 ⟨3039, 3071, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_190 :
    ltS64_boxOk 6 ⟨3071, 3103, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_191 :
    ltS64_boxOk 6 ⟨3103, 3135, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_192 :
    ltS64_boxOk 6 ⟨3135, 3167, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_193 :
    ltS64_boxOk 6 ⟨3167, 3199, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_194 :
    ltS64_boxOk 6 ⟨3199, 3231, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_195 :
    ltS64_boxOk 6 ⟨3231, 3263, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_196 :
    ltS64_boxOk 6 ⟨3263, 3295, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_197 :
    ltS64_boxOk 6 ⟨3295, 3327, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_198 :
    ltS64_boxOk 6 ⟨3327, 3359, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_199 :
    ltS64_boxOk 6 ⟨3359, 3391, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_200 :
    ltS64_boxOk 6 ⟨3391, 3423, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_201 :
    ltS64_boxOk 6 ⟨3423, 3455, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_202 :
    ltS64_boxOk 6 ⟨3455, 3487, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_203 :
    ltS64_boxOk 6 ⟨3487, 3519, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_204 :
    ltS64_boxOk 6 ⟨3519, 3583, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_205 :
    ltS64_boxOk 6 ⟨3583, 3647, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_206 :
    ltS64_boxOk 6 ⟨3647, 3711, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_207 :
    ltS64_boxOk 6 ⟨3711, 3775, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_208 :
    ltS64_boxOk 6 ⟨3775, 3839, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_209 :
    ltS64_boxOk 6 ⟨3839, 3903, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_210 :
    ltS64_boxOk 6 ⟨3903, 3967, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_211 :
    ltS64_boxOk 6 ⟨3967, 4031, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_212 :
    ltS64_boxOk 6 ⟨4031, 4095, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_213 :
    ltS64_boxOk 6 ⟨4095, 4159, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_214 :
    ltS64_boxOk 6 ⟨4159, 4223, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_215 :
    ltS64_boxOk 6 ⟨4223, 4287, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_216 :
    ltS64_boxOk 6 ⟨4287, 4351, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_217 :
    ltS64_boxOk 6 ⟨4351, 4415, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_218 :
    ltS64_boxOk 6 ⟨4415, 4479, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_219 :
    ltS64_boxOk 6 ⟨4479, 4543, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_220 :
    ltS64_boxOk 6 ⟨4543, 4671, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_221 :
    ltS64_boxOk 6 ⟨4671, 4799, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_222 :
    ltS64_boxOk 6 ⟨4799, 4927, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_223 :
    ltS64_boxOk 6 ⟨4927, 5055, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_224 :
    ltS64_boxOk 6 ⟨5055, 5183, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_225 :
    ltS64_boxOk 6 ⟨5183, 5311, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_226 :
    ltS64_boxOk 6 ⟨5311, 5439, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_227 :
    ltS64_boxOk 6 ⟨5439, 5567, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_228 :
    ltS64_boxOk 6 ⟨5567, 5695, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_229 :
    ltS64_boxOk 6 ⟨5695, 5823, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_230 :
    ltS64_boxOk 6 ⟨5823, 5951, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_231 :
    ltS64_boxOk 6 ⟨5951, 6079, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_232 :
    ltS64_boxOk 6 ⟨6079, 6207, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_233 :
    ltS64_boxOk 6 ⟨6207, 6335, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_234 :
    ltS64_boxOk 6 ⟨6335, 6463, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_235 :
    ltS64_boxOk 6 ⟨6463, 6719, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_236 :
    ltS64_boxOk 6 ⟨6719, 6975, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_237 :
    ltS64_boxOk 6 ⟨6975, 7231, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_238 :
    ltS64_boxOk 6 ⟨7231, 7487, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_239 :
    ltS64_boxOk 6 ⟨7487, 7743, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_240 :
    ltS64_boxOk 6 ⟨7743, 7999, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_241 :
    ltS64_boxOk 6 ⟨7999, 8255, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_242 :
    ltS64_boxOk 6 ⟨8255, 8511, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_243 :
    ltS64_boxOk 6 ⟨8511, 8767, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_244 :
    ltS64_boxOk 6 ⟨8767, 9023, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_245 :
    ltS64_boxOk 6 ⟨9023, 9279, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_246 :
    ltS64_boxOk 6 ⟨9279, 9535, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_247 :
    ltS64_boxOk 6 ⟨9535, 9791, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_248 :
    ltS64_boxOk 6 ⟨9791, 10047, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_249 :
    ltS64_boxOk 6 ⟨10047, 10559, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_250 :
    ltS64_boxOk 6 ⟨10559, 11071, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_251 :
    ltS64_boxOk 6 ⟨11071, 11583, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_252 :
    ltS64_boxOk 6 ⟨11583, 12095, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_253 :
    ltS64_boxOk 6 ⟨12095, 12607, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_254 :
    ltS64_boxOk 6 ⟨12607, 13119, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_255 :
    ltS64_boxOk 6 ⟨13119, 13631, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_256 :
    ltS64_boxOk 6 ⟨13631, 14143, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_257 :
    ltS64_boxOk 6 ⟨14143, 14655, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_258 :
    ltS64_boxOk 6 ⟨14655, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp6_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      6 60 1
      2061 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      6 60 1
      7 1 (ltS64_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_59 <|
  hr
private theorem ltS64_sp6_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      6 60 1
      2473 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      6 60 1
      2061 256 (ltS64_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_119 <|
  hr
private theorem ltS64_sp6_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      6 60 1
      2863 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      6 60 1
      2473 256 (ltS64_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_179 <|
  hr
private theorem ltS64_sp6_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      6 60 1
      7743 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      6 60 1
      2863 256 (ltS64_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_239 <|
  hr
private theorem ltS64_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      6 60 1
      7743 256 ltS64_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp6_258 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS64_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      6 60 1
      7 1 ltS64_sp6_boxes = true :=
  ltS64_sp6_ok_s0 <|
  ltS64_sp6_ok_s1 <|
  ltS64_sp6_ok_s2 <|
  ltS64_sp6_ok_s3 <|
  ltS64_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
