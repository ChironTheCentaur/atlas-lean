/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS55Core

/-!
# Single Spin Chunk 2 for `[0.51450, 0.51485] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS55` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS55_sp6_0 :
    ltS55_boxOk 6 ⟨1792, 1793, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_1 :
    ltS55_boxOk 6 ⟨1793, 1794, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_2 :
    ltS55_boxOk 6 ⟨1794, 1795, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_3 :
    ltS55_boxOk 6 ⟨1795, 1796, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_4 :
    ltS55_boxOk 6 ⟨1796, 1797, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_5 :
    ltS55_boxOk 6 ⟨1797, 1798, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_6 :
    ltS55_boxOk 6 ⟨1798, 1799, 256, 27, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_7 :
    ltS55_boxOk 6 ⟨3598, 3599, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_8 :
    ltS55_boxOk 6 ⟨3599, 3600, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_9 :
    ltS55_boxOk 6 ⟨3600, 3601, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_10 :
    ltS55_boxOk 6 ⟨3601, 3602, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_11 :
    ltS55_boxOk 6 ⟨3602, 3603, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_12 :
    ltS55_boxOk 6 ⟨3603, 3604, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_13 :
    ltS55_boxOk 6 ⟨3604, 3605, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_14 :
    ltS55_boxOk 6 ⟨3605, 3606, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_15 :
    ltS55_boxOk 6 ⟨1803, 1804, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_16 :
    ltS55_boxOk 6 ⟨1804, 1805, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_17 :
    ltS55_boxOk 6 ⟨1805, 1806, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_18 :
    ltS55_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_19 :
    ltS55_boxOk 6 ⟨1807, 1808, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_20 :
    ltS55_boxOk 6 ⟨1808, 1809, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_21 :
    ltS55_boxOk 6 ⟨1809, 1811, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_22 :
    ltS55_boxOk 6 ⟨1811, 1813, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_23 :
    ltS55_boxOk 6 ⟨1813, 1815, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_24 :
    ltS55_boxOk 6 ⟨1815, 1817, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_25 :
    ltS55_boxOk 6 ⟨1817, 1819, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_26 :
    ltS55_boxOk 6 ⟨1819, 1821, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_27 :
    ltS55_boxOk 6 ⟨1821, 1823, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_28 :
    ltS55_boxOk 6 ⟨1823, 1825, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_29 :
    ltS55_boxOk 6 ⟨1825, 1829, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_30 :
    ltS55_boxOk 6 ⟨1829, 1833, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_31 :
    ltS55_boxOk 6 ⟨1833, 1837, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_32 :
    ltS55_boxOk 6 ⟨1837, 1841, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_33 :
    ltS55_boxOk 6 ⟨1841, 1845, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_34 :
    ltS55_boxOk 6 ⟨1845, 1849, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_35 :
    ltS55_boxOk 6 ⟨1849, 1853, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_36 :
    ltS55_boxOk 6 ⟨1853, 1857, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_37 :
    ltS55_boxOk 6 ⟨1857, 1861, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_38 :
    ltS55_boxOk 6 ⟨1861, 1865, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_39 :
    ltS55_boxOk 6 ⟨1865, 1869, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_40 :
    ltS55_boxOk 6 ⟨1869, 1873, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_41 :
    ltS55_boxOk 6 ⟨1873, 1877, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_42 :
    ltS55_boxOk 6 ⟨1877, 1885, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_43 :
    ltS55_boxOk 6 ⟨1885, 1893, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_44 :
    ltS55_boxOk 6 ⟨1893, 1901, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_45 :
    ltS55_boxOk 6 ⟨1901, 1909, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_46 :
    ltS55_boxOk 6 ⟨1909, 1917, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_47 :
    ltS55_boxOk 6 ⟨1917, 1925, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_48 :
    ltS55_boxOk 6 ⟨1925, 1933, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_49 :
    ltS55_boxOk 6 ⟨1933, 1941, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_50 :
    ltS55_boxOk 6 ⟨1941, 1949, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_51 :
    ltS55_boxOk 6 ⟨1949, 1957, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_52 :
    ltS55_boxOk 6 ⟨1957, 1965, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_53 :
    ltS55_boxOk 6 ⟨1965, 1973, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_54 :
    ltS55_boxOk 6 ⟨1973, 1981, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_55 :
    ltS55_boxOk 6 ⟨1981, 1989, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_56 :
    ltS55_boxOk 6 ⟨1989, 1997, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_57 :
    ltS55_boxOk 6 ⟨1997, 2005, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_58 :
    ltS55_boxOk 6 ⟨2005, 2013, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_59 :
    ltS55_boxOk 6 ⟨2013, 2021, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_60 :
    ltS55_boxOk 6 ⟨2021, 2029, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_61 :
    ltS55_boxOk 6 ⟨2029, 2037, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_62 :
    ltS55_boxOk 6 ⟨2037, 2045, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_63 :
    ltS55_boxOk 6 ⟨2045, 2053, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_64 :
    ltS55_boxOk 6 ⟨2053, 2061, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_65 :
    ltS55_boxOk 6 ⟨2061, 2069, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_66 :
    ltS55_boxOk 6 ⟨2069, 2077, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_67 :
    ltS55_boxOk 6 ⟨2077, 2085, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_68 :
    ltS55_boxOk 6 ⟨2085, 2093, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_69 :
    ltS55_boxOk 6 ⟨2093, 2101, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_70 :
    ltS55_boxOk 6 ⟨2101, 2109, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_71 :
    ltS55_boxOk 6 ⟨2109, 2117, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_72 :
    ltS55_boxOk 6 ⟨2117, 2125, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_73 :
    ltS55_boxOk 6 ⟨2125, 2133, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_74 :
    ltS55_boxOk 6 ⟨2133, 2141, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_75 :
    ltS55_boxOk 6 ⟨2141, 2149, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_76 :
    ltS55_boxOk 6 ⟨2149, 2157, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_77 :
    ltS55_boxOk 6 ⟨2157, 2165, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_78 :
    ltS55_boxOk 6 ⟨2165, 2173, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_79 :
    ltS55_boxOk 6 ⟨2173, 2181, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_80 :
    ltS55_boxOk 6 ⟨2181, 2189, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_81 :
    ltS55_boxOk 6 ⟨2189, 2197, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_82 :
    ltS55_boxOk 6 ⟨2197, 2205, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_83 :
    ltS55_boxOk 6 ⟨2205, 2213, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_84 :
    ltS55_boxOk 6 ⟨2213, 2221, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_85 :
    ltS55_boxOk 6 ⟨2221, 2229, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_86 :
    ltS55_boxOk 6 ⟨2229, 2237, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_87 :
    ltS55_boxOk 6 ⟨2237, 2245, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_88 :
    ltS55_boxOk 6 ⟨2245, 2253, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_89 :
    ltS55_boxOk 6 ⟨2253, 2261, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_90 :
    ltS55_boxOk 6 ⟨2261, 2269, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_91 :
    ltS55_boxOk 6 ⟨2269, 2277, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_92 :
    ltS55_boxOk 6 ⟨2277, 2285, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_93 :
    ltS55_boxOk 6 ⟨2285, 2293, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_94 :
    ltS55_boxOk 6 ⟨2293, 2301, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_95 :
    ltS55_boxOk 6 ⟨2301, 2309, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_96 :
    ltS55_boxOk 6 ⟨2309, 2317, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_97 :
    ltS55_boxOk 6 ⟨2317, 2325, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_98 :
    ltS55_boxOk 6 ⟨2325, 2333, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_99 :
    ltS55_boxOk 6 ⟨2333, 2341, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_100 :
    ltS55_boxOk 6 ⟨2341, 2349, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_101 :
    ltS55_boxOk 6 ⟨2349, 2357, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_102 :
    ltS55_boxOk 6 ⟨2357, 2365, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_103 :
    ltS55_boxOk 6 ⟨2365, 2373, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_104 :
    ltS55_boxOk 6 ⟨2373, 2381, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_105 :
    ltS55_boxOk 6 ⟨2381, 2389, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_106 :
    ltS55_boxOk 6 ⟨2389, 2397, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_107 :
    ltS55_boxOk 6 ⟨2397, 2405, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_108 :
    ltS55_boxOk 6 ⟨2405, 2413, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_109 :
    ltS55_boxOk 6 ⟨2413, 2417, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_110 :
    ltS55_boxOk 6 ⟨2417, 2421, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_111 :
    ltS55_boxOk 6 ⟨2421, 2425, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_112 :
    ltS55_boxOk 6 ⟨2425, 2429, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_113 :
    ltS55_boxOk 6 ⟨2429, 2433, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_114 :
    ltS55_boxOk 6 ⟨2433, 2437, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_115 :
    ltS55_boxOk 6 ⟨2437, 2441, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_116 :
    ltS55_boxOk 6 ⟨2441, 2445, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_117 :
    ltS55_boxOk 6 ⟨2445, 2449, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_118 :
    ltS55_boxOk 6 ⟨2449, 2453, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_119 :
    ltS55_boxOk 6 ⟨2453, 2457, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_120 :
    ltS55_boxOk 6 ⟨2457, 2461, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_121 :
    ltS55_boxOk 6 ⟨2461, 2465, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_122 :
    ltS55_boxOk 6 ⟨2465, 2469, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_123 :
    ltS55_boxOk 6 ⟨2469, 2473, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_124 :
    ltS55_boxOk 6 ⟨2473, 2477, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_125 :
    ltS55_boxOk 6 ⟨2477, 2479, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_126 :
    ltS55_boxOk 6 ⟨2479, 2481, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_127 :
    ltS55_boxOk 6 ⟨2481, 2483, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_128 :
    ltS55_boxOk 6 ⟨2483, 2485, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_129 :
    ltS55_boxOk 6 ⟨2485, 2487, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_130 :
    ltS55_boxOk 6 ⟨2487, 2489, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_131 :
    ltS55_boxOk 6 ⟨2489, 2491, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_132 :
    ltS55_boxOk 6 ⟨2491, 2493, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_133 :
    ltS55_boxOk 6 ⟨2493, 2495, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_134 :
    ltS55_boxOk 6 ⟨2495, 2497, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_135 :
    ltS55_boxOk 6 ⟨2497, 2499, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_136 :
    ltS55_boxOk 6 ⟨2499, 2501, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_137 :
    ltS55_boxOk 6 ⟨2501, 2503, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_138 :
    ltS55_boxOk 6 ⟨2503, 2505, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_139 :
    ltS55_boxOk 6 ⟨2505, 2507, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_140 :
    ltS55_boxOk 6 ⟨2507, 2509, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_141 :
    ltS55_boxOk 6 ⟨2509, 2511, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_142 :
    ltS55_boxOk 6 ⟨2511, 2513, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_143 :
    ltS55_boxOk 6 ⟨2513, 2517, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_144 :
    ltS55_boxOk 6 ⟨2517, 2521, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_145 :
    ltS55_boxOk 6 ⟨2521, 2525, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_146 :
    ltS55_boxOk 6 ⟨2525, 2529, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_147 :
    ltS55_boxOk 6 ⟨2529, 2533, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_148 :
    ltS55_boxOk 6 ⟨2533, 2537, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_149 :
    ltS55_boxOk 6 ⟨2537, 2541, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_150 :
    ltS55_boxOk 6 ⟨2541, 2545, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_151 :
    ltS55_boxOk 6 ⟨2545, 2549, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_152 :
    ltS55_boxOk 6 ⟨2549, 2553, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_153 :
    ltS55_boxOk 6 ⟨2553, 2557, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_154 :
    ltS55_boxOk 6 ⟨2557, 2561, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_155 :
    ltS55_boxOk 6 ⟨2561, 2569, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_156 :
    ltS55_boxOk 6 ⟨2569, 2577, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_157 :
    ltS55_boxOk 6 ⟨2577, 2585, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_158 :
    ltS55_boxOk 6 ⟨2585, 2593, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_159 :
    ltS55_boxOk 6 ⟨2593, 2601, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_160 :
    ltS55_boxOk 6 ⟨2601, 2609, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_161 :
    ltS55_boxOk 6 ⟨2609, 2617, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_162 :
    ltS55_boxOk 6 ⟨2617, 2625, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_163 :
    ltS55_boxOk 6 ⟨2625, 2633, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_164 :
    ltS55_boxOk 6 ⟨2633, 2641, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_165 :
    ltS55_boxOk 6 ⟨2641, 2649, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_166 :
    ltS55_boxOk 6 ⟨2649, 2657, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_167 :
    ltS55_boxOk 6 ⟨2657, 2665, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_168 :
    ltS55_boxOk 6 ⟨2665, 2681, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_169 :
    ltS55_boxOk 6 ⟨2681, 2697, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_170 :
    ltS55_boxOk 6 ⟨2697, 2713, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_171 :
    ltS55_boxOk 6 ⟨2713, 2729, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_172 :
    ltS55_boxOk 6 ⟨2729, 2745, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_173 :
    ltS55_boxOk 6 ⟨2745, 2761, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_174 :
    ltS55_boxOk 6 ⟨2761, 2777, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_175 :
    ltS55_boxOk 6 ⟨2777, 2793, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_176 :
    ltS55_boxOk 6 ⟨2793, 2809, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_177 :
    ltS55_boxOk 6 ⟨2809, 2825, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_178 :
    ltS55_boxOk 6 ⟨2825, 2841, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_179 :
    ltS55_boxOk 6 ⟨2841, 2857, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_180 :
    ltS55_boxOk 6 ⟨2857, 2873, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_181 :
    ltS55_boxOk 6 ⟨2873, 2889, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_182 :
    ltS55_boxOk 6 ⟨2889, 2921, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_183 :
    ltS55_boxOk 6 ⟨2921, 2953, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_184 :
    ltS55_boxOk 6 ⟨2953, 2985, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_185 :
    ltS55_boxOk 6 ⟨2985, 3017, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_186 :
    ltS55_boxOk 6 ⟨3017, 3049, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_187 :
    ltS55_boxOk 6 ⟨3049, 3081, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_188 :
    ltS55_boxOk 6 ⟨3081, 3113, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_189 :
    ltS55_boxOk 6 ⟨3113, 3145, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_190 :
    ltS55_boxOk 6 ⟨3145, 3177, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_191 :
    ltS55_boxOk 6 ⟨3177, 3209, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_192 :
    ltS55_boxOk 6 ⟨3209, 3241, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_193 :
    ltS55_boxOk 6 ⟨3241, 3273, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_194 :
    ltS55_boxOk 6 ⟨3273, 3305, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_195 :
    ltS55_boxOk 6 ⟨3305, 3337, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_196 :
    ltS55_boxOk 6 ⟨3337, 3401, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_197 :
    ltS55_boxOk 6 ⟨3401, 3465, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_198 :
    ltS55_boxOk 6 ⟨3465, 3529, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_199 :
    ltS55_boxOk 6 ⟨3529, 3593, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_200 :
    ltS55_boxOk 6 ⟨3593, 3657, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_201 :
    ltS55_boxOk 6 ⟨3657, 3721, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_202 :
    ltS55_boxOk 6 ⟨3721, 3785, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_203 :
    ltS55_boxOk 6 ⟨3785, 3849, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_204 :
    ltS55_boxOk 6 ⟨3849, 3913, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_205 :
    ltS55_boxOk 6 ⟨3913, 3977, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_206 :
    ltS55_boxOk 6 ⟨3977, 4041, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_207 :
    ltS55_boxOk 6 ⟨4041, 4105, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_208 :
    ltS55_boxOk 6 ⟨4105, 4169, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_209 :
    ltS55_boxOk 6 ⟨4169, 4297, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_210 :
    ltS55_boxOk 6 ⟨4297, 4425, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_211 :
    ltS55_boxOk 6 ⟨4425, 4553, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_212 :
    ltS55_boxOk 6 ⟨4553, 4681, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_213 :
    ltS55_boxOk 6 ⟨4681, 4809, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_214 :
    ltS55_boxOk 6 ⟨4809, 4937, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_215 :
    ltS55_boxOk 6 ⟨4937, 5065, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_216 :
    ltS55_boxOk 6 ⟨5065, 5193, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_217 :
    ltS55_boxOk 6 ⟨5193, 5321, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_218 :
    ltS55_boxOk 6 ⟨5321, 5449, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_219 :
    ltS55_boxOk 6 ⟨5449, 5577, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_220 :
    ltS55_boxOk 6 ⟨5577, 5705, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_221 :
    ltS55_boxOk 6 ⟨5705, 5961, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_222 :
    ltS55_boxOk 6 ⟨5961, 6217, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_223 :
    ltS55_boxOk 6 ⟨6217, 6473, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_224 :
    ltS55_boxOk 6 ⟨6473, 6729, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_225 :
    ltS55_boxOk 6 ⟨6729, 6985, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_226 :
    ltS55_boxOk 6 ⟨6985, 7241, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_227 :
    ltS55_boxOk 6 ⟨7241, 7497, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_228 :
    ltS55_boxOk 6 ⟨7497, 7753, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_229 :
    ltS55_boxOk 6 ⟨7753, 8009, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_230 :
    ltS55_boxOk 6 ⟨8009, 8265, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_231 :
    ltS55_boxOk 6 ⟨8265, 8521, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_232 :
    ltS55_boxOk 6 ⟨8521, 8777, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_233 :
    ltS55_boxOk 6 ⟨8777, 9289, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_234 :
    ltS55_boxOk 6 ⟨9289, 9801, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_235 :
    ltS55_boxOk 6 ⟨9801, 10313, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_236 :
    ltS55_boxOk 6 ⟨10313, 10825, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_237 :
    ltS55_boxOk 6 ⟨10825, 11337, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_238 :
    ltS55_boxOk 6 ⟨11337, 11849, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_239 :
    ltS55_boxOk 6 ⟨11849, 12361, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_240 :
    ltS55_boxOk 6 ⟨12361, 12873, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_241 :
    ltS55_boxOk 6 ⟨12873, 13385, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_242 :
    ltS55_boxOk 6 ⟨13385, 13897, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_243 :
    ltS55_boxOk 6 ⟨13897, 14409, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_244 :
    ltS55_boxOk 6 ⟨14409, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp6_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      6 60 1
      2021 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      6 60 1
      7 1 (ltS55_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_59 <|
  hr
private theorem ltS55_sp6_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      6 60 1
      2457 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      6 60 1
      2021 256 (ltS55_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_119 <|
  hr
private theorem ltS55_sp6_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      6 60 1
      2857 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      6 60 1
      2457 256 (ltS55_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_179 <|
  hr
private theorem ltS55_sp6_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      6 60 1
      12361 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      6 60 1
      2857 256 (ltS55_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_239 <|
  hr
private theorem ltS55_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      6 60 1
      12361 256 ltS55_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp6_244 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS55_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      6 60 1
      7 1 ltS55_sp6_boxes = true :=
  ltS55_sp6_ok_s0 <|
  ltS55_sp6_ok_s1 <|
  ltS55_sp6_ok_s2 <|
  ltS55_sp6_ok_s3 <|
  ltS55_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
