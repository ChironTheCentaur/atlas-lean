/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaCore

/-!
# Single Spin Chunk 2 for `[0.501125, 0.5013125] (Δ_ε ≥ 1.0899)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS1abba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abba_sp6_0 :
    ltS1abba_boxOk 6 ⟨3584, 3585, 512, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_1 :
    ltS1abba_boxOk 6 ⟨3585, 3586, 512, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_2 :
    ltS1abba_boxOk 6 ⟨1793, 1794, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_3 :
    ltS1abba_boxOk 6 ⟨1794, 1795, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_4 :
    ltS1abba_boxOk 6 ⟨1795, 1796, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_5 :
    ltS1abba_boxOk 6 ⟨1796, 1797, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_6 :
    ltS1abba_boxOk 6 ⟨1797, 1798, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_7 :
    ltS1abba_boxOk 6 ⟨1798, 1799, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_8 :
    ltS1abba_boxOk 6 ⟨1799, 1800, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_9 :
    ltS1abba_boxOk 6 ⟨1800, 1801, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_10 :
    ltS1abba_boxOk 6 ⟨1801, 1803, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_11 :
    ltS1abba_boxOk 6 ⟨1803, 1805, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_12 :
    ltS1abba_boxOk 6 ⟨1805, 1807, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_13 :
    ltS1abba_boxOk 6 ⟨1807, 1809, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_14 :
    ltS1abba_boxOk 6 ⟨1809, 1811, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_15 :
    ltS1abba_boxOk 6 ⟨1811, 1813, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_16 :
    ltS1abba_boxOk 6 ⟨1813, 1815, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_17 :
    ltS1abba_boxOk 6 ⟨1815, 1817, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_18 :
    ltS1abba_boxOk 6 ⟨1817, 1819, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_19 :
    ltS1abba_boxOk 6 ⟨1819, 1821, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_20 :
    ltS1abba_boxOk 6 ⟨1821, 1823, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_21 :
    ltS1abba_boxOk 6 ⟨1823, 1825, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_22 :
    ltS1abba_boxOk 6 ⟨1825, 1829, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_23 :
    ltS1abba_boxOk 6 ⟨1829, 1833, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_24 :
    ltS1abba_boxOk 6 ⟨1833, 1837, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_25 :
    ltS1abba_boxOk 6 ⟨1837, 1841, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_26 :
    ltS1abba_boxOk 6 ⟨1841, 1845, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_27 :
    ltS1abba_boxOk 6 ⟨1845, 1849, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_28 :
    ltS1abba_boxOk 6 ⟨1849, 1853, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_29 :
    ltS1abba_boxOk 6 ⟨1853, 1857, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_30 :
    ltS1abba_boxOk 6 ⟨1857, 1861, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_31 :
    ltS1abba_boxOk 6 ⟨1861, 1865, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_32 :
    ltS1abba_boxOk 6 ⟨1865, 1869, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_33 :
    ltS1abba_boxOk 6 ⟨1869, 1873, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_34 :
    ltS1abba_boxOk 6 ⟨1873, 1877, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_35 :
    ltS1abba_boxOk 6 ⟨1877, 1881, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_36 :
    ltS1abba_boxOk 6 ⟨1881, 1885, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_37 :
    ltS1abba_boxOk 6 ⟨1885, 1889, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_38 :
    ltS1abba_boxOk 6 ⟨1889, 1893, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_39 :
    ltS1abba_boxOk 6 ⟨1893, 1897, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_40 :
    ltS1abba_boxOk 6 ⟨1897, 1901, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_41 :
    ltS1abba_boxOk 6 ⟨1901, 1905, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_42 :
    ltS1abba_boxOk 6 ⟨1905, 1909, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_43 :
    ltS1abba_boxOk 6 ⟨1909, 1917, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_44 :
    ltS1abba_boxOk 6 ⟨1917, 1925, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_45 :
    ltS1abba_boxOk 6 ⟨1925, 1933, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_46 :
    ltS1abba_boxOk 6 ⟨1933, 1941, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_47 :
    ltS1abba_boxOk 6 ⟨1941, 1949, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_48 :
    ltS1abba_boxOk 6 ⟨1949, 1957, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_49 :
    ltS1abba_boxOk 6 ⟨1957, 1965, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_50 :
    ltS1abba_boxOk 6 ⟨1965, 1973, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_51 :
    ltS1abba_boxOk 6 ⟨1973, 1981, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_52 :
    ltS1abba_boxOk 6 ⟨1981, 1989, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_53 :
    ltS1abba_boxOk 6 ⟨1989, 1997, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_54 :
    ltS1abba_boxOk 6 ⟨1997, 2005, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_55 :
    ltS1abba_boxOk 6 ⟨2005, 2013, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_56 :
    ltS1abba_boxOk 6 ⟨2013, 2021, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_57 :
    ltS1abba_boxOk 6 ⟨2021, 2029, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_58 :
    ltS1abba_boxOk 6 ⟨2029, 2037, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_59 :
    ltS1abba_boxOk 6 ⟨2037, 2045, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_60 :
    ltS1abba_boxOk 6 ⟨2045, 2053, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_61 :
    ltS1abba_boxOk 6 ⟨2053, 2061, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_62 :
    ltS1abba_boxOk 6 ⟨2061, 2069, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_63 :
    ltS1abba_boxOk 6 ⟨2069, 2077, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_64 :
    ltS1abba_boxOk 6 ⟨2077, 2085, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_65 :
    ltS1abba_boxOk 6 ⟨2085, 2093, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_66 :
    ltS1abba_boxOk 6 ⟨2093, 2101, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_67 :
    ltS1abba_boxOk 6 ⟨2101, 2109, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_68 :
    ltS1abba_boxOk 6 ⟨2109, 2117, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_69 :
    ltS1abba_boxOk 6 ⟨2117, 2125, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_70 :
    ltS1abba_boxOk 6 ⟨2125, 2133, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_71 :
    ltS1abba_boxOk 6 ⟨2133, 2141, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_72 :
    ltS1abba_boxOk 6 ⟨2141, 2149, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_73 :
    ltS1abba_boxOk 6 ⟨2149, 2157, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_74 :
    ltS1abba_boxOk 6 ⟨2157, 2165, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_75 :
    ltS1abba_boxOk 6 ⟨2165, 2173, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_76 :
    ltS1abba_boxOk 6 ⟨2173, 2181, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_77 :
    ltS1abba_boxOk 6 ⟨2181, 2189, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_78 :
    ltS1abba_boxOk 6 ⟨2189, 2197, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_79 :
    ltS1abba_boxOk 6 ⟨2197, 2205, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_80 :
    ltS1abba_boxOk 6 ⟨2205, 2213, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_81 :
    ltS1abba_boxOk 6 ⟨2213, 2221, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_82 :
    ltS1abba_boxOk 6 ⟨2221, 2237, 256, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_83 :
    ltS1abba_boxOk 6 ⟨2237, 2253, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_84 :
    ltS1abba_boxOk 6 ⟨2253, 2269, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_85 :
    ltS1abba_boxOk 6 ⟨2269, 2285, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_86 :
    ltS1abba_boxOk 6 ⟨2285, 2301, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_87 :
    ltS1abba_boxOk 6 ⟨2301, 2317, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_88 :
    ltS1abba_boxOk 6 ⟨2317, 2333, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_89 :
    ltS1abba_boxOk 6 ⟨2333, 2349, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_90 :
    ltS1abba_boxOk 6 ⟨2349, 2365, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_91 :
    ltS1abba_boxOk 6 ⟨2365, 2381, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_92 :
    ltS1abba_boxOk 6 ⟨2381, 2397, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_93 :
    ltS1abba_boxOk 6 ⟨2397, 2413, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_94 :
    ltS1abba_boxOk 6 ⟨2413, 2429, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_95 :
    ltS1abba_boxOk 6 ⟨2429, 2445, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_96 :
    ltS1abba_boxOk 6 ⟨2445, 2461, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_97 :
    ltS1abba_boxOk 6 ⟨2461, 2477, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_98 :
    ltS1abba_boxOk 6 ⟨2477, 2493, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_99 :
    ltS1abba_boxOk 6 ⟨2493, 2509, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_100 :
    ltS1abba_boxOk 6 ⟨2509, 2525, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_101 :
    ltS1abba_boxOk 6 ⟨2525, 2541, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_102 :
    ltS1abba_boxOk 6 ⟨2541, 2557, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_103 :
    ltS1abba_boxOk 6 ⟨2557, 2573, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_104 :
    ltS1abba_boxOk 6 ⟨2573, 2589, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_105 :
    ltS1abba_boxOk 6 ⟨2589, 2605, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_106 :
    ltS1abba_boxOk 6 ⟨2605, 2621, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_107 :
    ltS1abba_boxOk 6 ⟨2621, 2637, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_108 :
    ltS1abba_boxOk 6 ⟨2637, 2669, 256, 15, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_109 :
    ltS1abba_boxOk 6 ⟨2669, 2701, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_110 :
    ltS1abba_boxOk 6 ⟨2701, 2733, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_111 :
    ltS1abba_boxOk 6 ⟨2733, 2765, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_112 :
    ltS1abba_boxOk 6 ⟨2765, 2797, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_113 :
    ltS1abba_boxOk 6 ⟨2797, 2829, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_114 :
    ltS1abba_boxOk 6 ⟨2829, 2861, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_115 :
    ltS1abba_boxOk 6 ⟨2861, 2893, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_116 :
    ltS1abba_boxOk 6 ⟨2893, 2925, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_117 :
    ltS1abba_boxOk 6 ⟨2925, 2957, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_118 :
    ltS1abba_boxOk 6 ⟨2957, 2989, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_119 :
    ltS1abba_boxOk 6 ⟨2989, 3021, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_120 :
    ltS1abba_boxOk 6 ⟨3021, 3053, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_121 :
    ltS1abba_boxOk 6 ⟨3053, 3085, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_122 :
    ltS1abba_boxOk 6 ⟨3085, 3117, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_123 :
    ltS1abba_boxOk 6 ⟨3117, 3149, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_124 :
    ltS1abba_boxOk 6 ⟨3149, 3181, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_125 :
    ltS1abba_boxOk 6 ⟨3181, 3245, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_126 :
    ltS1abba_boxOk 6 ⟨3245, 3309, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_127 :
    ltS1abba_boxOk 6 ⟨3309, 3373, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_128 :
    ltS1abba_boxOk 6 ⟨3373, 3437, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_129 :
    ltS1abba_boxOk 6 ⟨3437, 3501, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_130 :
    ltS1abba_boxOk 6 ⟨3501, 3565, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_131 :
    ltS1abba_boxOk 6 ⟨3565, 3629, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_132 :
    ltS1abba_boxOk 6 ⟨3629, 3693, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_133 :
    ltS1abba_boxOk 6 ⟨3693, 3757, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_134 :
    ltS1abba_boxOk 6 ⟨3757, 3821, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_135 :
    ltS1abba_boxOk 6 ⟨3821, 3885, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_136 :
    ltS1abba_boxOk 6 ⟨3885, 3949, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_137 :
    ltS1abba_boxOk 6 ⟨3949, 4013, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_138 :
    ltS1abba_boxOk 6 ⟨4013, 4141, 256, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_139 :
    ltS1abba_boxOk 6 ⟨4141, 4269, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_140 :
    ltS1abba_boxOk 6 ⟨4269, 4397, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_141 :
    ltS1abba_boxOk 6 ⟨4397, 4525, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_142 :
    ltS1abba_boxOk 6 ⟨4525, 4653, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_143 :
    ltS1abba_boxOk 6 ⟨4653, 4781, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_144 :
    ltS1abba_boxOk 6 ⟨4781, 4909, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_145 :
    ltS1abba_boxOk 6 ⟨4909, 5037, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_146 :
    ltS1abba_boxOk 6 ⟨5037, 5165, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_147 :
    ltS1abba_boxOk 6 ⟨5165, 5293, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_148 :
    ltS1abba_boxOk 6 ⟨5293, 5421, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_149 :
    ltS1abba_boxOk 6 ⟨5421, 5677, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_150 :
    ltS1abba_boxOk 6 ⟨5677, 5933, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_151 :
    ltS1abba_boxOk 6 ⟨5933, 6189, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_152 :
    ltS1abba_boxOk 6 ⟨6189, 6445, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_153 :
    ltS1abba_boxOk 6 ⟨6445, 6701, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_154 :
    ltS1abba_boxOk 6 ⟨6701, 6957, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_155 :
    ltS1abba_boxOk 6 ⟨6957, 7213, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_156 :
    ltS1abba_boxOk 6 ⟨7213, 7469, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_157 :
    ltS1abba_boxOk 6 ⟨7469, 7725, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_158 :
    ltS1abba_boxOk 6 ⟨7725, 7981, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_159 :
    ltS1abba_boxOk 6 ⟨7981, 8493, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_160 :
    ltS1abba_boxOk 6 ⟨8493, 9005, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_161 :
    ltS1abba_boxOk 6 ⟨9005, 9517, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_162 :
    ltS1abba_boxOk 6 ⟨19034, 19757, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_163 :
    ltS1abba_boxOk 6 ⟨19757, 20480, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      6 40 1
      2045 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      6 40 1
      7 1 (ltS1abba_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_59 <|
  hr
private theorem ltS1abba_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      6 40 1
      3021 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      6 40 1
      2045 256 (ltS1abba_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_119 <|
  hr
private theorem ltS1abba_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      6 40 1
      3021 256 ltS1abba_sp6_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp6_163 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abba_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      6 40 1
      7 1 ltS1abba_sp6_boxes = true :=
  ltS1abba_sp6_ok_s0 <|
  ltS1abba_sp6_ok_s1 <|
  ltS1abba_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
