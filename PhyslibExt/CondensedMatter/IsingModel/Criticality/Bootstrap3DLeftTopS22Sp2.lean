/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS22Core

/-!
# Single Spin Chunk 2 for `[0.5040, 0.5044] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS22` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS22_sp6_0 :
    ltS22_boxOk 6 ⟨1792, 1793, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_1 :
    ltS22_boxOk 6 ⟨1793, 1794, 256, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_2 :
    ltS22_boxOk 6 ⟨3588, 3589, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_3 :
    ltS22_boxOk 6 ⟨3589, 3590, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_4 :
    ltS22_boxOk 6 ⟨3590, 3591, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_5 :
    ltS22_boxOk 6 ⟨3591, 3592, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_6 :
    ltS22_boxOk 6 ⟨1796, 1797, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_7 :
    ltS22_boxOk 6 ⟨1797, 1798, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_8 :
    ltS22_boxOk 6 ⟨1798, 1799, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_9 :
    ltS22_boxOk 6 ⟨1799, 1800, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_10 :
    ltS22_boxOk 6 ⟨1800, 1801, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_11 :
    ltS22_boxOk 6 ⟨1801, 1802, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_12 :
    ltS22_boxOk 6 ⟨1802, 1803, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_13 :
    ltS22_boxOk 6 ⟨1803, 1804, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_14 :
    ltS22_boxOk 6 ⟨1804, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_15 :
    ltS22_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_16 :
    ltS22_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_17 :
    ltS22_boxOk 6 ⟨1807, 1809, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_18 :
    ltS22_boxOk 6 ⟨1809, 1811, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_19 :
    ltS22_boxOk 6 ⟨1811, 1813, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_20 :
    ltS22_boxOk 6 ⟨1813, 1815, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_21 :
    ltS22_boxOk 6 ⟨1815, 1817, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_22 :
    ltS22_boxOk 6 ⟨1817, 1819, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_23 :
    ltS22_boxOk 6 ⟨1819, 1821, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_24 :
    ltS22_boxOk 6 ⟨1821, 1823, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_25 :
    ltS22_boxOk 6 ⟨1823, 1825, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_26 :
    ltS22_boxOk 6 ⟨1825, 1827, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_27 :
    ltS22_boxOk 6 ⟨1827, 1829, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_28 :
    ltS22_boxOk 6 ⟨1829, 1831, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_29 :
    ltS22_boxOk 6 ⟨1831, 1833, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_30 :
    ltS22_boxOk 6 ⟨1833, 1835, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_31 :
    ltS22_boxOk 6 ⟨1835, 1839, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_32 :
    ltS22_boxOk 6 ⟨1839, 1843, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_33 :
    ltS22_boxOk 6 ⟨1843, 1847, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_34 :
    ltS22_boxOk 6 ⟨1847, 1851, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_35 :
    ltS22_boxOk 6 ⟨1851, 1855, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_36 :
    ltS22_boxOk 6 ⟨1855, 1859, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_37 :
    ltS22_boxOk 6 ⟨1859, 1863, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_38 :
    ltS22_boxOk 6 ⟨1863, 1867, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_39 :
    ltS22_boxOk 6 ⟨1867, 1871, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_40 :
    ltS22_boxOk 6 ⟨1871, 1875, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_41 :
    ltS22_boxOk 6 ⟨1875, 1879, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_42 :
    ltS22_boxOk 6 ⟨1879, 1883, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_43 :
    ltS22_boxOk 6 ⟨1883, 1887, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_44 :
    ltS22_boxOk 6 ⟨1887, 1891, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_45 :
    ltS22_boxOk 6 ⟨1891, 1895, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_46 :
    ltS22_boxOk 6 ⟨1895, 1899, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_47 :
    ltS22_boxOk 6 ⟨1899, 1903, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_48 :
    ltS22_boxOk 6 ⟨1903, 1907, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_49 :
    ltS22_boxOk 6 ⟨1907, 1911, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_50 :
    ltS22_boxOk 6 ⟨1911, 1915, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_51 :
    ltS22_boxOk 6 ⟨1915, 1919, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_52 :
    ltS22_boxOk 6 ⟨1919, 1923, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_53 :
    ltS22_boxOk 6 ⟨1923, 1927, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_54 :
    ltS22_boxOk 6 ⟨1927, 1931, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_55 :
    ltS22_boxOk 6 ⟨1931, 1935, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_56 :
    ltS22_boxOk 6 ⟨1935, 1939, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_57 :
    ltS22_boxOk 6 ⟨1939, 1943, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_58 :
    ltS22_boxOk 6 ⟨1943, 1947, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_59 :
    ltS22_boxOk 6 ⟨1947, 1951, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_60 :
    ltS22_boxOk 6 ⟨1951, 1959, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_61 :
    ltS22_boxOk 6 ⟨1959, 1967, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_62 :
    ltS22_boxOk 6 ⟨1967, 1975, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_63 :
    ltS22_boxOk 6 ⟨1975, 1983, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_64 :
    ltS22_boxOk 6 ⟨1983, 1991, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_65 :
    ltS22_boxOk 6 ⟨1991, 1999, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_66 :
    ltS22_boxOk 6 ⟨1999, 2007, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_67 :
    ltS22_boxOk 6 ⟨2007, 2015, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_68 :
    ltS22_boxOk 6 ⟨2015, 2023, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_69 :
    ltS22_boxOk 6 ⟨2023, 2031, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_70 :
    ltS22_boxOk 6 ⟨2031, 2039, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_71 :
    ltS22_boxOk 6 ⟨2039, 2047, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_72 :
    ltS22_boxOk 6 ⟨2047, 2055, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_73 :
    ltS22_boxOk 6 ⟨2055, 2063, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_74 :
    ltS22_boxOk 6 ⟨2063, 2071, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_75 :
    ltS22_boxOk 6 ⟨2071, 2079, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_76 :
    ltS22_boxOk 6 ⟨2079, 2087, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_77 :
    ltS22_boxOk 6 ⟨2087, 2095, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_78 :
    ltS22_boxOk 6 ⟨2095, 2103, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_79 :
    ltS22_boxOk 6 ⟨2103, 2111, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_80 :
    ltS22_boxOk 6 ⟨2111, 2119, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_81 :
    ltS22_boxOk 6 ⟨2119, 2127, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_82 :
    ltS22_boxOk 6 ⟨2127, 2135, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_83 :
    ltS22_boxOk 6 ⟨2135, 2143, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_84 :
    ltS22_boxOk 6 ⟨2143, 2151, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_85 :
    ltS22_boxOk 6 ⟨2151, 2159, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_86 :
    ltS22_boxOk 6 ⟨2159, 2167, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_87 :
    ltS22_boxOk 6 ⟨2167, 2175, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_88 :
    ltS22_boxOk 6 ⟨2175, 2183, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_89 :
    ltS22_boxOk 6 ⟨2183, 2191, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_90 :
    ltS22_boxOk 6 ⟨2191, 2199, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_91 :
    ltS22_boxOk 6 ⟨2199, 2207, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_92 :
    ltS22_boxOk 6 ⟨2207, 2215, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_93 :
    ltS22_boxOk 6 ⟨2215, 2223, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_94 :
    ltS22_boxOk 6 ⟨2223, 2227, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_95 :
    ltS22_boxOk 6 ⟨2227, 2231, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_96 :
    ltS22_boxOk 6 ⟨2231, 2235, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_97 :
    ltS22_boxOk 6 ⟨2235, 2239, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_98 :
    ltS22_boxOk 6 ⟨2239, 2243, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_99 :
    ltS22_boxOk 6 ⟨2243, 2247, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_100 :
    ltS22_boxOk 6 ⟨2247, 2251, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_101 :
    ltS22_boxOk 6 ⟨2251, 2255, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_102 :
    ltS22_boxOk 6 ⟨2255, 2259, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_103 :
    ltS22_boxOk 6 ⟨2259, 2263, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_104 :
    ltS22_boxOk 6 ⟨2263, 2267, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_105 :
    ltS22_boxOk 6 ⟨2267, 2271, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_106 :
    ltS22_boxOk 6 ⟨2271, 2275, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_107 :
    ltS22_boxOk 6 ⟨2275, 2279, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_108 :
    ltS22_boxOk 6 ⟨2279, 2283, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_109 :
    ltS22_boxOk 6 ⟨2283, 2287, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_110 :
    ltS22_boxOk 6 ⟨2287, 2291, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_111 :
    ltS22_boxOk 6 ⟨2291, 2295, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_112 :
    ltS22_boxOk 6 ⟨2295, 2299, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_113 :
    ltS22_boxOk 6 ⟨2299, 2303, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_114 :
    ltS22_boxOk 6 ⟨2303, 2307, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_115 :
    ltS22_boxOk 6 ⟨2307, 2311, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_116 :
    ltS22_boxOk 6 ⟨2311, 2315, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_117 :
    ltS22_boxOk 6 ⟨2315, 2319, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_118 :
    ltS22_boxOk 6 ⟨2319, 2323, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_119 :
    ltS22_boxOk 6 ⟨2323, 2327, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_120 :
    ltS22_boxOk 6 ⟨2327, 2331, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_121 :
    ltS22_boxOk 6 ⟨2331, 2335, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_122 :
    ltS22_boxOk 6 ⟨2335, 2339, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_123 :
    ltS22_boxOk 6 ⟨2339, 2343, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_124 :
    ltS22_boxOk 6 ⟨2343, 2347, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_125 :
    ltS22_boxOk 6 ⟨2347, 2351, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_126 :
    ltS22_boxOk 6 ⟨2351, 2355, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_127 :
    ltS22_boxOk 6 ⟨2355, 2359, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_128 :
    ltS22_boxOk 6 ⟨2359, 2363, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_129 :
    ltS22_boxOk 6 ⟨2363, 2367, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_130 :
    ltS22_boxOk 6 ⟨2367, 2371, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_131 :
    ltS22_boxOk 6 ⟨2371, 2375, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_132 :
    ltS22_boxOk 6 ⟨2375, 2379, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_133 :
    ltS22_boxOk 6 ⟨2379, 2383, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_134 :
    ltS22_boxOk 6 ⟨2383, 2387, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_135 :
    ltS22_boxOk 6 ⟨2387, 2391, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_136 :
    ltS22_boxOk 6 ⟨2391, 2395, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_137 :
    ltS22_boxOk 6 ⟨2395, 2399, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_138 :
    ltS22_boxOk 6 ⟨2399, 2403, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_139 :
    ltS22_boxOk 6 ⟨2403, 2407, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_140 :
    ltS22_boxOk 6 ⟨2407, 2411, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_141 :
    ltS22_boxOk 6 ⟨2411, 2415, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_142 :
    ltS22_boxOk 6 ⟨2415, 2419, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_143 :
    ltS22_boxOk 6 ⟨2419, 2421, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_144 :
    ltS22_boxOk 6 ⟨2421, 2423, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_145 :
    ltS22_boxOk 6 ⟨2423, 2425, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_146 :
    ltS22_boxOk 6 ⟨2425, 2427, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_147 :
    ltS22_boxOk 6 ⟨2427, 2429, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_148 :
    ltS22_boxOk 6 ⟨2429, 2431, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_149 :
    ltS22_boxOk 6 ⟨2431, 2433, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_150 :
    ltS22_boxOk 6 ⟨2433, 2435, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_151 :
    ltS22_boxOk 6 ⟨2435, 2437, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_152 :
    ltS22_boxOk 6 ⟨2437, 2439, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_153 :
    ltS22_boxOk 6 ⟨2439, 2441, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_154 :
    ltS22_boxOk 6 ⟨2441, 2443, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_155 :
    ltS22_boxOk 6 ⟨2443, 2445, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_156 :
    ltS22_boxOk 6 ⟨2445, 2447, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_157 :
    ltS22_boxOk 6 ⟨2447, 2449, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_158 :
    ltS22_boxOk 6 ⟨2449, 2451, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_159 :
    ltS22_boxOk 6 ⟨2451, 2453, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_160 :
    ltS22_boxOk 6 ⟨2453, 2455, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_161 :
    ltS22_boxOk 6 ⟨2455, 2457, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_162 :
    ltS22_boxOk 6 ⟨2457, 2459, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_163 :
    ltS22_boxOk 6 ⟨2459, 2461, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_164 :
    ltS22_boxOk 6 ⟨2461, 2463, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_165 :
    ltS22_boxOk 6 ⟨2463, 2465, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_166 :
    ltS22_boxOk 6 ⟨2465, 2467, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_167 :
    ltS22_boxOk 6 ⟨2467, 2469, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_168 :
    ltS22_boxOk 6 ⟨2469, 2471, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_169 :
    ltS22_boxOk 6 ⟨2471, 2473, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_170 :
    ltS22_boxOk 6 ⟨2473, 2475, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_171 :
    ltS22_boxOk 6 ⟨2475, 2477, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_172 :
    ltS22_boxOk 6 ⟨2477, 2479, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_173 :
    ltS22_boxOk 6 ⟨2479, 2481, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_174 :
    ltS22_boxOk 6 ⟨2481, 2483, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_175 :
    ltS22_boxOk 6 ⟨2483, 2485, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_176 :
    ltS22_boxOk 6 ⟨2485, 2487, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_177 :
    ltS22_boxOk 6 ⟨2487, 2489, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_178 :
    ltS22_boxOk 6 ⟨2489, 2491, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_179 :
    ltS22_boxOk 6 ⟨2491, 2493, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_180 :
    ltS22_boxOk 6 ⟨2493, 2495, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_181 :
    ltS22_boxOk 6 ⟨2495, 2497, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_182 :
    ltS22_boxOk 6 ⟨2497, 2499, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_183 :
    ltS22_boxOk 6 ⟨2499, 2501, 256, 26, 9, 2⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_184 :
    ltS22_boxOk 6 ⟨2501, 2502, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_185 :
    ltS22_boxOk 6 ⟨2502, 2503, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_186 :
    ltS22_boxOk 6 ⟨2503, 2504, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_187 :
    ltS22_boxOk 6 ⟨1252, 1253, 128, 26, 9, 2⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_188 :
    ltS22_boxOk 6 ⟨1253, 1254, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_189 :
    ltS22_boxOk 6 ⟨1254, 1255, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_190 :
    ltS22_boxOk 6 ⟨1255, 1256, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_191 :
    ltS22_boxOk 6 ⟨1256, 1257, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_192 :
    ltS22_boxOk 6 ⟨1257, 1258, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_193 :
    ltS22_boxOk 6 ⟨1258, 1259, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_194 :
    ltS22_boxOk 6 ⟨1259, 1260, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_195 :
    ltS22_boxOk 6 ⟨1260, 1261, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_196 :
    ltS22_boxOk 6 ⟨1261, 1262, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_197 :
    ltS22_boxOk 6 ⟨1262, 1263, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_198 :
    ltS22_boxOk 6 ⟨1263, 1264, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_199 :
    ltS22_boxOk 6 ⟨1264, 1265, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_200 :
    ltS22_boxOk 6 ⟨1265, 1266, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_201 :
    ltS22_boxOk 6 ⟨1266, 1267, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_202 :
    ltS22_boxOk 6 ⟨1267, 1268, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_203 :
    ltS22_boxOk 6 ⟨1268, 1269, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_204 :
    ltS22_boxOk 6 ⟨1269, 1270, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_205 :
    ltS22_boxOk 6 ⟨1270, 1271, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_206 :
    ltS22_boxOk 6 ⟨1271, 1272, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_207 :
    ltS22_boxOk 6 ⟨1272, 1273, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_208 :
    ltS22_boxOk 6 ⟨1273, 1274, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_209 :
    ltS22_boxOk 6 ⟨1274, 1275, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_210 :
    ltS22_boxOk 6 ⟨1275, 1276, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_211 :
    ltS22_boxOk 6 ⟨1276, 1277, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_212 :
    ltS22_boxOk 6 ⟨1277, 1278, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_213 :
    ltS22_boxOk 6 ⟨1278, 1279, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_214 :
    ltS22_boxOk 6 ⟨1279, 1280, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_215 :
    ltS22_boxOk 6 ⟨1280, 1281, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_216 :
    ltS22_boxOk 6 ⟨1281, 1282, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_217 :
    ltS22_boxOk 6 ⟨1282, 1283, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_218 :
    ltS22_boxOk 6 ⟨1283, 1284, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_219 :
    ltS22_boxOk 6 ⟨1284, 1285, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_220 :
    ltS22_boxOk 6 ⟨1285, 1286, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_221 :
    ltS22_boxOk 6 ⟨1286, 1287, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_222 :
    ltS22_boxOk 6 ⟨1287, 1288, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_223 :
    ltS22_boxOk 6 ⟨1288, 1289, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_224 :
    ltS22_boxOk 6 ⟨1289, 1291, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_225 :
    ltS22_boxOk 6 ⟨1291, 1293, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_226 :
    ltS22_boxOk 6 ⟨1293, 1295, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_227 :
    ltS22_boxOk 6 ⟨1295, 1297, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_228 :
    ltS22_boxOk 6 ⟨1297, 1299, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_229 :
    ltS22_boxOk 6 ⟨1299, 1301, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_230 :
    ltS22_boxOk 6 ⟨1301, 1303, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_231 :
    ltS22_boxOk 6 ⟨1303, 1305, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_232 :
    ltS22_boxOk 6 ⟨1305, 1307, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_233 :
    ltS22_boxOk 6 ⟨1307, 1309, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_234 :
    ltS22_boxOk 6 ⟨1309, 1311, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_235 :
    ltS22_boxOk 6 ⟨1311, 1313, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_236 :
    ltS22_boxOk 6 ⟨1313, 1315, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_237 :
    ltS22_boxOk 6 ⟨1315, 1317, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_238 :
    ltS22_boxOk 6 ⟨1317, 1319, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_239 :
    ltS22_boxOk 6 ⟨1319, 1321, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_240 :
    ltS22_boxOk 6 ⟨1321, 1323, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_241 :
    ltS22_boxOk 6 ⟨1323, 1325, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_242 :
    ltS22_boxOk 6 ⟨1325, 1327, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_243 :
    ltS22_boxOk 6 ⟨1327, 1329, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_244 :
    ltS22_boxOk 6 ⟨1329, 1331, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_245 :
    ltS22_boxOk 6 ⟨1331, 1333, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_246 :
    ltS22_boxOk 6 ⟨1333, 1335, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_247 :
    ltS22_boxOk 6 ⟨1335, 1337, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_248 :
    ltS22_boxOk 6 ⟨1337, 1339, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_249 :
    ltS22_boxOk 6 ⟨1339, 1341, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_250 :
    ltS22_boxOk 6 ⟨1341, 1343, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_251 :
    ltS22_boxOk 6 ⟨1343, 1345, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_252 :
    ltS22_boxOk 6 ⟨1345, 1347, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_253 :
    ltS22_boxOk 6 ⟨1347, 1349, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_254 :
    ltS22_boxOk 6 ⟨1349, 1351, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_255 :
    ltS22_boxOk 6 ⟨1351, 1353, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_256 :
    ltS22_boxOk 6 ⟨1353, 1355, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_257 :
    ltS22_boxOk 6 ⟨1355, 1357, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_258 :
    ltS22_boxOk 6 ⟨1357, 1361, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_259 :
    ltS22_boxOk 6 ⟨1361, 1365, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_260 :
    ltS22_boxOk 6 ⟨1365, 1369, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_261 :
    ltS22_boxOk 6 ⟨1369, 1373, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_262 :
    ltS22_boxOk 6 ⟨1373, 1377, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_263 :
    ltS22_boxOk 6 ⟨1377, 1381, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_264 :
    ltS22_boxOk 6 ⟨1381, 1385, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_265 :
    ltS22_boxOk 6 ⟨1385, 1389, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_266 :
    ltS22_boxOk 6 ⟨1389, 1393, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_267 :
    ltS22_boxOk 6 ⟨1393, 1397, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_268 :
    ltS22_boxOk 6 ⟨1397, 1401, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_269 :
    ltS22_boxOk 6 ⟨1401, 1405, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_270 :
    ltS22_boxOk 6 ⟨1405, 1409, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_271 :
    ltS22_boxOk 6 ⟨1409, 1413, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_272 :
    ltS22_boxOk 6 ⟨1413, 1417, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_273 :
    ltS22_boxOk 6 ⟨1417, 1421, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_274 :
    ltS22_boxOk 6 ⟨1421, 1425, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_275 :
    ltS22_boxOk 6 ⟨1425, 1429, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_276 :
    ltS22_boxOk 6 ⟨1429, 1433, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_277 :
    ltS22_boxOk 6 ⟨1433, 1437, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_278 :
    ltS22_boxOk 6 ⟨1437, 1441, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_279 :
    ltS22_boxOk 6 ⟨1441, 1445, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_280 :
    ltS22_boxOk 6 ⟨1445, 1449, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_281 :
    ltS22_boxOk 6 ⟨1449, 1453, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_282 :
    ltS22_boxOk 6 ⟨1453, 1457, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_283 :
    ltS22_boxOk 6 ⟨1457, 1461, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_284 :
    ltS22_boxOk 6 ⟨1461, 1465, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_285 :
    ltS22_boxOk 6 ⟨1465, 1469, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_286 :
    ltS22_boxOk 6 ⟨1469, 1473, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_287 :
    ltS22_boxOk 6 ⟨1473, 1477, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_288 :
    ltS22_boxOk 6 ⟨1477, 1481, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_289 :
    ltS22_boxOk 6 ⟨1481, 1485, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_290 :
    ltS22_boxOk 6 ⟨1485, 1489, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_291 :
    ltS22_boxOk 6 ⟨1489, 1493, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_292 :
    ltS22_boxOk 6 ⟨1493, 1497, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_293 :
    ltS22_boxOk 6 ⟨1497, 1501, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_294 :
    ltS22_boxOk 6 ⟨1501, 1505, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_295 :
    ltS22_boxOk 6 ⟨1505, 1509, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_296 :
    ltS22_boxOk 6 ⟨1509, 1513, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_297 :
    ltS22_boxOk 6 ⟨1513, 1521, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_298 :
    ltS22_boxOk 6 ⟨1521, 1529, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_299 :
    ltS22_boxOk 6 ⟨1529, 1537, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_300 :
    ltS22_boxOk 6 ⟨1537, 1545, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_301 :
    ltS22_boxOk 6 ⟨1545, 1553, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_302 :
    ltS22_boxOk 6 ⟨1553, 1561, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_303 :
    ltS22_boxOk 6 ⟨1561, 1569, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_304 :
    ltS22_boxOk 6 ⟨1569, 1577, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_305 :
    ltS22_boxOk 6 ⟨1577, 1585, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_306 :
    ltS22_boxOk 6 ⟨1585, 1593, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_307 :
    ltS22_boxOk 6 ⟨1593, 1601, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_308 :
    ltS22_boxOk 6 ⟨1601, 1609, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_309 :
    ltS22_boxOk 6 ⟨1609, 1617, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_310 :
    ltS22_boxOk 6 ⟨1617, 1625, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_311 :
    ltS22_boxOk 6 ⟨1625, 1633, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_312 :
    ltS22_boxOk 6 ⟨1633, 1641, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_313 :
    ltS22_boxOk 6 ⟨1641, 1649, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_314 :
    ltS22_boxOk 6 ⟨1649, 1657, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_315 :
    ltS22_boxOk 6 ⟨1657, 1665, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_316 :
    ltS22_boxOk 6 ⟨1665, 1673, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_317 :
    ltS22_boxOk 6 ⟨1673, 1681, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_318 :
    ltS22_boxOk 6 ⟨1681, 1689, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_319 :
    ltS22_boxOk 6 ⟨1689, 1697, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_320 :
    ltS22_boxOk 6 ⟨1697, 1705, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_321 :
    ltS22_boxOk 6 ⟨1705, 1713, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_322 :
    ltS22_boxOk 6 ⟨1713, 1721, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_323 :
    ltS22_boxOk 6 ⟨1721, 1729, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_324 :
    ltS22_boxOk 6 ⟨1729, 1737, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_325 :
    ltS22_boxOk 6 ⟨1737, 1745, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_326 :
    ltS22_boxOk 6 ⟨1745, 1753, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_327 :
    ltS22_boxOk 6 ⟨1753, 1761, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_328 :
    ltS22_boxOk 6 ⟨1761, 1769, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_329 :
    ltS22_boxOk 6 ⟨1769, 1777, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_330 :
    ltS22_boxOk 6 ⟨1777, 1785, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_331 :
    ltS22_boxOk 6 ⟨1785, 1801, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_332 :
    ltS22_boxOk 6 ⟨1801, 1817, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_333 :
    ltS22_boxOk 6 ⟨1817, 1833, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_334 :
    ltS22_boxOk 6 ⟨1833, 1849, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_335 :
    ltS22_boxOk 6 ⟨1849, 1865, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_336 :
    ltS22_boxOk 6 ⟨1865, 1881, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_337 :
    ltS22_boxOk 6 ⟨1881, 1897, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_338 :
    ltS22_boxOk 6 ⟨1897, 1913, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_339 :
    ltS22_boxOk 6 ⟨1913, 1929, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_340 :
    ltS22_boxOk 6 ⟨1929, 1945, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_341 :
    ltS22_boxOk 6 ⟨1945, 1961, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_342 :
    ltS22_boxOk 6 ⟨1961, 1977, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_343 :
    ltS22_boxOk 6 ⟨1977, 1993, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_344 :
    ltS22_boxOk 6 ⟨1993, 2009, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_345 :
    ltS22_boxOk 6 ⟨2009, 2025, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_346 :
    ltS22_boxOk 6 ⟨2025, 2041, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_347 :
    ltS22_boxOk 6 ⟨2041, 2057, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_348 :
    ltS22_boxOk 6 ⟨2057, 2073, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_349 :
    ltS22_boxOk 6 ⟨2073, 2089, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_350 :
    ltS22_boxOk 6 ⟨2089, 2105, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_351 :
    ltS22_boxOk 6 ⟨2105, 2121, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_352 :
    ltS22_boxOk 6 ⟨2121, 2137, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_353 :
    ltS22_boxOk 6 ⟨2137, 2153, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_354 :
    ltS22_boxOk 6 ⟨2153, 2169, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_355 :
    ltS22_boxOk 6 ⟨2169, 2185, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_356 :
    ltS22_boxOk 6 ⟨2185, 2201, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_357 :
    ltS22_boxOk 6 ⟨2201, 2217, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_358 :
    ltS22_boxOk 6 ⟨2217, 2249, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_359 :
    ltS22_boxOk 6 ⟨2249, 2281, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_360 :
    ltS22_boxOk 6 ⟨2281, 2313, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_361 :
    ltS22_boxOk 6 ⟨2313, 2345, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_362 :
    ltS22_boxOk 6 ⟨2345, 2377, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_363 :
    ltS22_boxOk 6 ⟨2377, 2409, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_364 :
    ltS22_boxOk 6 ⟨2409, 2441, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_365 :
    ltS22_boxOk 6 ⟨2441, 2473, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_366 :
    ltS22_boxOk 6 ⟨2473, 2505, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_367 :
    ltS22_boxOk 6 ⟨2505, 2537, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_368 :
    ltS22_boxOk 6 ⟨2537, 2569, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_369 :
    ltS22_boxOk 6 ⟨2569, 2601, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_370 :
    ltS22_boxOk 6 ⟨2601, 2633, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_371 :
    ltS22_boxOk 6 ⟨2633, 2665, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_372 :
    ltS22_boxOk 6 ⟨2665, 2697, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_373 :
    ltS22_boxOk 6 ⟨2697, 2729, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_374 :
    ltS22_boxOk 6 ⟨2729, 2761, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_375 :
    ltS22_boxOk 6 ⟨2761, 2793, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_376 :
    ltS22_boxOk 6 ⟨2793, 2825, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_377 :
    ltS22_boxOk 6 ⟨2825, 2857, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_378 :
    ltS22_boxOk 6 ⟨2857, 2889, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_379 :
    ltS22_boxOk 6 ⟨2889, 2921, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_380 :
    ltS22_boxOk 6 ⟨2921, 2953, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_381 :
    ltS22_boxOk 6 ⟨2953, 3017, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_382 :
    ltS22_boxOk 6 ⟨3017, 3081, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_383 :
    ltS22_boxOk 6 ⟨3081, 3145, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_384 :
    ltS22_boxOk 6 ⟨3145, 3209, 128, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_385 :
    ltS22_boxOk 6 ⟨3209, 3273, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_386 :
    ltS22_boxOk 6 ⟨3273, 3337, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_387 :
    ltS22_boxOk 6 ⟨3337, 3401, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_388 :
    ltS22_boxOk 6 ⟨3401, 3465, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_389 :
    ltS22_boxOk 6 ⟨3465, 3529, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_390 :
    ltS22_boxOk 6 ⟨3529, 3593, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_391 :
    ltS22_boxOk 6 ⟨3593, 3657, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_392 :
    ltS22_boxOk 6 ⟨3657, 3721, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_393 :
    ltS22_boxOk 6 ⟨3721, 3785, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_394 :
    ltS22_boxOk 6 ⟨3785, 3849, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_395 :
    ltS22_boxOk 6 ⟨3849, 3913, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_396 :
    ltS22_boxOk 6 ⟨3913, 3977, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_397 :
    ltS22_boxOk 6 ⟨3977, 4041, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_398 :
    ltS22_boxOk 6 ⟨4041, 4105, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_399 :
    ltS22_boxOk 6 ⟨4105, 4169, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_400 :
    ltS22_boxOk 6 ⟨4169, 4233, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_401 :
    ltS22_boxOk 6 ⟨4233, 4297, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_402 :
    ltS22_boxOk 6 ⟨4297, 4425, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_403 :
    ltS22_boxOk 6 ⟨4425, 4553, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_404 :
    ltS22_boxOk 6 ⟨4553, 4681, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_405 :
    ltS22_boxOk 6 ⟨4681, 4809, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_406 :
    ltS22_boxOk 6 ⟨4809, 4937, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_407 :
    ltS22_boxOk 6 ⟨4937, 5065, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_408 :
    ltS22_boxOk 6 ⟨5065, 5193, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_409 :
    ltS22_boxOk 6 ⟨5193, 5321, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_410 :
    ltS22_boxOk 6 ⟨5321, 5449, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_411 :
    ltS22_boxOk 6 ⟨5449, 5577, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_412 :
    ltS22_boxOk 6 ⟨5577, 5705, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_413 :
    ltS22_boxOk 6 ⟨5705, 5833, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_414 :
    ltS22_boxOk 6 ⟨5833, 5961, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_415 :
    ltS22_boxOk 6 ⟨5961, 6089, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_416 :
    ltS22_boxOk 6 ⟨6089, 6217, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_417 :
    ltS22_boxOk 6 ⟨6217, 6345, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_418 :
    ltS22_boxOk 6 ⟨6345, 6473, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_419 :
    ltS22_boxOk 6 ⟨6473, 6601, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_420 :
    ltS22_boxOk 6 ⟨6601, 6729, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_421 :
    ltS22_boxOk 6 ⟨6729, 6857, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_422 :
    ltS22_boxOk 6 ⟨6857, 6985, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_423 :
    ltS22_boxOk 6 ⟨6985, 7241, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_424 :
    ltS22_boxOk 6 ⟨14482, 14921, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_425 :
    ltS22_boxOk 6 ⟨14921, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      1951 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      7 1 (ltS22_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_59 <|
  hr
private theorem ltS22_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      2327 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      1951 256 (ltS22_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_119 <|
  hr
private theorem ltS22_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      2493 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      2327 256 (ltS22_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_179 <|
  hr
private theorem ltS22_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      1321 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      2493 256 (ltS22_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_239 <|
  hr
private theorem ltS22_sp6_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      1537 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      1321 128 (ltS22_sp6_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_299 <|
  hr
private theorem ltS22_sp6_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      2281 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      1537 128 (ltS22_sp6_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_359 <|
  hr
private theorem ltS22_sp6_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      6601 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      2281 128 (ltS22_sp6_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_419 <|
  hr
private theorem ltS22_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      6601 128 ltS22_sp6_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp6_425 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS22_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      6 60 1
      7 1 ltS22_sp6_boxes = true :=
  ltS22_sp6_ok_s0 <|
  ltS22_sp6_ok_s1 <|
  ltS22_sp6_ok_s2 <|
  ltS22_sp6_ok_s3 <|
  ltS22_sp6_ok_s4 <|
  ltS22_sp6_ok_s5 <|
  ltS22_sp6_ok_s6 <|
  ltS22_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
