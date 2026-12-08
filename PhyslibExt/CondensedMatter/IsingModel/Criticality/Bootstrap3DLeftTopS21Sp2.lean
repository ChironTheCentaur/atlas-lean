/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS21Core

/-!
# Single Spin Chunk 2 for `[0.5035, 0.5040] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS21` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS21_sp6_0 :
    ltS21_boxOk 6 ⟨1792, 1793, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_1 :
    ltS21_boxOk 6 ⟨1793, 1794, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_2 :
    ltS21_boxOk 6 ⟨1794, 1795, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_3 :
    ltS21_boxOk 6 ⟨1795, 1796, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_4 :
    ltS21_boxOk 6 ⟨1796, 1797, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_5 :
    ltS21_boxOk 6 ⟨1797, 1798, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_6 :
    ltS21_boxOk 6 ⟨1798, 1799, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_7 :
    ltS21_boxOk 6 ⟨1799, 1800, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_8 :
    ltS21_boxOk 6 ⟨1800, 1801, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_9 :
    ltS21_boxOk 6 ⟨1801, 1802, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_10 :
    ltS21_boxOk 6 ⟨1802, 1803, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_11 :
    ltS21_boxOk 6 ⟨1803, 1804, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_12 :
    ltS21_boxOk 6 ⟨1804, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_13 :
    ltS21_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_14 :
    ltS21_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_15 :
    ltS21_boxOk 6 ⟨1807, 1809, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_16 :
    ltS21_boxOk 6 ⟨1809, 1811, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_17 :
    ltS21_boxOk 6 ⟨1811, 1813, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_18 :
    ltS21_boxOk 6 ⟨1813, 1815, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_19 :
    ltS21_boxOk 6 ⟨1815, 1817, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_20 :
    ltS21_boxOk 6 ⟨1817, 1819, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_21 :
    ltS21_boxOk 6 ⟨1819, 1821, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_22 :
    ltS21_boxOk 6 ⟨1821, 1823, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_23 :
    ltS21_boxOk 6 ⟨1823, 1825, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_24 :
    ltS21_boxOk 6 ⟨1825, 1827, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_25 :
    ltS21_boxOk 6 ⟨1827, 1829, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_26 :
    ltS21_boxOk 6 ⟨1829, 1831, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_27 :
    ltS21_boxOk 6 ⟨1831, 1833, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_28 :
    ltS21_boxOk 6 ⟨1833, 1835, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_29 :
    ltS21_boxOk 6 ⟨1835, 1839, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_30 :
    ltS21_boxOk 6 ⟨1839, 1843, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_31 :
    ltS21_boxOk 6 ⟨1843, 1847, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_32 :
    ltS21_boxOk 6 ⟨1847, 1851, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_33 :
    ltS21_boxOk 6 ⟨1851, 1855, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_34 :
    ltS21_boxOk 6 ⟨1855, 1859, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_35 :
    ltS21_boxOk 6 ⟨1859, 1863, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_36 :
    ltS21_boxOk 6 ⟨1863, 1867, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_37 :
    ltS21_boxOk 6 ⟨1867, 1871, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_38 :
    ltS21_boxOk 6 ⟨1871, 1875, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_39 :
    ltS21_boxOk 6 ⟨1875, 1879, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_40 :
    ltS21_boxOk 6 ⟨1879, 1883, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_41 :
    ltS21_boxOk 6 ⟨1883, 1887, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_42 :
    ltS21_boxOk 6 ⟨1887, 1891, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_43 :
    ltS21_boxOk 6 ⟨1891, 1895, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_44 :
    ltS21_boxOk 6 ⟨1895, 1899, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_45 :
    ltS21_boxOk 6 ⟨1899, 1903, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_46 :
    ltS21_boxOk 6 ⟨1903, 1907, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_47 :
    ltS21_boxOk 6 ⟨1907, 1911, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_48 :
    ltS21_boxOk 6 ⟨1911, 1915, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_49 :
    ltS21_boxOk 6 ⟨1915, 1919, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_50 :
    ltS21_boxOk 6 ⟨1919, 1923, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_51 :
    ltS21_boxOk 6 ⟨1923, 1927, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_52 :
    ltS21_boxOk 6 ⟨1927, 1931, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_53 :
    ltS21_boxOk 6 ⟨1931, 1935, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_54 :
    ltS21_boxOk 6 ⟨1935, 1939, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_55 :
    ltS21_boxOk 6 ⟨1939, 1943, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_56 :
    ltS21_boxOk 6 ⟨1943, 1947, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_57 :
    ltS21_boxOk 6 ⟨1947, 1951, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_58 :
    ltS21_boxOk 6 ⟨1951, 1959, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_59 :
    ltS21_boxOk 6 ⟨1959, 1967, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_60 :
    ltS21_boxOk 6 ⟨1967, 1975, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_61 :
    ltS21_boxOk 6 ⟨1975, 1983, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_62 :
    ltS21_boxOk 6 ⟨1983, 1991, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_63 :
    ltS21_boxOk 6 ⟨1991, 1999, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_64 :
    ltS21_boxOk 6 ⟨1999, 2007, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_65 :
    ltS21_boxOk 6 ⟨2007, 2015, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_66 :
    ltS21_boxOk 6 ⟨2015, 2023, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_67 :
    ltS21_boxOk 6 ⟨2023, 2031, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_68 :
    ltS21_boxOk 6 ⟨2031, 2039, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_69 :
    ltS21_boxOk 6 ⟨2039, 2047, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_70 :
    ltS21_boxOk 6 ⟨2047, 2055, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_71 :
    ltS21_boxOk 6 ⟨2055, 2063, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_72 :
    ltS21_boxOk 6 ⟨2063, 2071, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_73 :
    ltS21_boxOk 6 ⟨2071, 2079, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_74 :
    ltS21_boxOk 6 ⟨2079, 2087, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_75 :
    ltS21_boxOk 6 ⟨2087, 2095, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_76 :
    ltS21_boxOk 6 ⟨2095, 2103, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_77 :
    ltS21_boxOk 6 ⟨2103, 2111, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_78 :
    ltS21_boxOk 6 ⟨2111, 2119, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_79 :
    ltS21_boxOk 6 ⟨2119, 2127, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_80 :
    ltS21_boxOk 6 ⟨2127, 2135, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_81 :
    ltS21_boxOk 6 ⟨2135, 2143, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_82 :
    ltS21_boxOk 6 ⟨2143, 2151, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_83 :
    ltS21_boxOk 6 ⟨2151, 2159, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_84 :
    ltS21_boxOk 6 ⟨2159, 2167, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_85 :
    ltS21_boxOk 6 ⟨2167, 2175, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_86 :
    ltS21_boxOk 6 ⟨2175, 2183, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_87 :
    ltS21_boxOk 6 ⟨2183, 2191, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_88 :
    ltS21_boxOk 6 ⟨2191, 2199, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_89 :
    ltS21_boxOk 6 ⟨2199, 2207, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_90 :
    ltS21_boxOk 6 ⟨2207, 2215, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_91 :
    ltS21_boxOk 6 ⟨2215, 2223, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_92 :
    ltS21_boxOk 6 ⟨2223, 2227, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_93 :
    ltS21_boxOk 6 ⟨2227, 2231, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_94 :
    ltS21_boxOk 6 ⟨2231, 2235, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_95 :
    ltS21_boxOk 6 ⟨2235, 2239, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_96 :
    ltS21_boxOk 6 ⟨2239, 2243, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_97 :
    ltS21_boxOk 6 ⟨2243, 2247, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_98 :
    ltS21_boxOk 6 ⟨2247, 2251, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_99 :
    ltS21_boxOk 6 ⟨2251, 2255, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_100 :
    ltS21_boxOk 6 ⟨2255, 2259, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_101 :
    ltS21_boxOk 6 ⟨2259, 2263, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_102 :
    ltS21_boxOk 6 ⟨2263, 2267, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_103 :
    ltS21_boxOk 6 ⟨2267, 2271, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_104 :
    ltS21_boxOk 6 ⟨2271, 2275, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_105 :
    ltS21_boxOk 6 ⟨2275, 2279, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_106 :
    ltS21_boxOk 6 ⟨2279, 2283, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_107 :
    ltS21_boxOk 6 ⟨2283, 2287, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_108 :
    ltS21_boxOk 6 ⟨2287, 2291, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_109 :
    ltS21_boxOk 6 ⟨2291, 2295, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_110 :
    ltS21_boxOk 6 ⟨2295, 2299, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_111 :
    ltS21_boxOk 6 ⟨2299, 2303, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_112 :
    ltS21_boxOk 6 ⟨2303, 2307, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_113 :
    ltS21_boxOk 6 ⟨2307, 2311, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_114 :
    ltS21_boxOk 6 ⟨2311, 2315, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_115 :
    ltS21_boxOk 6 ⟨2315, 2319, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_116 :
    ltS21_boxOk 6 ⟨2319, 2323, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_117 :
    ltS21_boxOk 6 ⟨2323, 2327, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_118 :
    ltS21_boxOk 6 ⟨2327, 2331, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_119 :
    ltS21_boxOk 6 ⟨2331, 2335, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_120 :
    ltS21_boxOk 6 ⟨2335, 2339, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_121 :
    ltS21_boxOk 6 ⟨2339, 2343, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_122 :
    ltS21_boxOk 6 ⟨2343, 2347, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_123 :
    ltS21_boxOk 6 ⟨2347, 2351, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_124 :
    ltS21_boxOk 6 ⟨2351, 2355, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_125 :
    ltS21_boxOk 6 ⟨2355, 2359, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_126 :
    ltS21_boxOk 6 ⟨2359, 2363, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_127 :
    ltS21_boxOk 6 ⟨2363, 2367, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_128 :
    ltS21_boxOk 6 ⟨2367, 2371, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_129 :
    ltS21_boxOk 6 ⟨2371, 2375, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_130 :
    ltS21_boxOk 6 ⟨2375, 2379, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_131 :
    ltS21_boxOk 6 ⟨2379, 2383, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_132 :
    ltS21_boxOk 6 ⟨2383, 2387, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_133 :
    ltS21_boxOk 6 ⟨2387, 2391, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_134 :
    ltS21_boxOk 6 ⟨2391, 2395, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_135 :
    ltS21_boxOk 6 ⟨2395, 2399, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_136 :
    ltS21_boxOk 6 ⟨2399, 2403, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_137 :
    ltS21_boxOk 6 ⟨2403, 2407, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_138 :
    ltS21_boxOk 6 ⟨2407, 2411, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_139 :
    ltS21_boxOk 6 ⟨2411, 2415, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_140 :
    ltS21_boxOk 6 ⟨2415, 2419, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_141 :
    ltS21_boxOk 6 ⟨2419, 2423, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_142 :
    ltS21_boxOk 6 ⟨2423, 2425, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_143 :
    ltS21_boxOk 6 ⟨2425, 2427, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_144 :
    ltS21_boxOk 6 ⟨2427, 2429, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_145 :
    ltS21_boxOk 6 ⟨2429, 2431, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_146 :
    ltS21_boxOk 6 ⟨2431, 2433, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_147 :
    ltS21_boxOk 6 ⟨2433, 2435, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_148 :
    ltS21_boxOk 6 ⟨2435, 2437, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_149 :
    ltS21_boxOk 6 ⟨2437, 2439, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_150 :
    ltS21_boxOk 6 ⟨2439, 2441, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_151 :
    ltS21_boxOk 6 ⟨2441, 2443, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_152 :
    ltS21_boxOk 6 ⟨2443, 2445, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_153 :
    ltS21_boxOk 6 ⟨2445, 2447, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_154 :
    ltS21_boxOk 6 ⟨2447, 2449, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_155 :
    ltS21_boxOk 6 ⟨2449, 2451, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_156 :
    ltS21_boxOk 6 ⟨2451, 2453, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_157 :
    ltS21_boxOk 6 ⟨2453, 2455, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_158 :
    ltS21_boxOk 6 ⟨2455, 2457, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_159 :
    ltS21_boxOk 6 ⟨2457, 2459, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_160 :
    ltS21_boxOk 6 ⟨2459, 2461, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_161 :
    ltS21_boxOk 6 ⟨2461, 2463, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_162 :
    ltS21_boxOk 6 ⟨2463, 2465, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_163 :
    ltS21_boxOk 6 ⟨2465, 2467, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_164 :
    ltS21_boxOk 6 ⟨2467, 2469, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_165 :
    ltS21_boxOk 6 ⟨2469, 2471, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_166 :
    ltS21_boxOk 6 ⟨2471, 2473, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_167 :
    ltS21_boxOk 6 ⟨2473, 2475, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_168 :
    ltS21_boxOk 6 ⟨2475, 2477, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_169 :
    ltS21_boxOk 6 ⟨2477, 2479, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_170 :
    ltS21_boxOk 6 ⟨2479, 2481, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_171 :
    ltS21_boxOk 6 ⟨2481, 2483, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_172 :
    ltS21_boxOk 6 ⟨2483, 2485, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_173 :
    ltS21_boxOk 6 ⟨2485, 2487, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_174 :
    ltS21_boxOk 6 ⟨2487, 2489, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_175 :
    ltS21_boxOk 6 ⟨2489, 2491, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_176 :
    ltS21_boxOk 6 ⟨2491, 2493, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_177 :
    ltS21_boxOk 6 ⟨2493, 2495, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_178 :
    ltS21_boxOk 6 ⟨2495, 2497, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_179 :
    ltS21_boxOk 6 ⟨2497, 2499, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_180 :
    ltS21_boxOk 6 ⟨2499, 2501, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_181 :
    ltS21_boxOk 6 ⟨2501, 2503, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_182 :
    ltS21_boxOk 6 ⟨2503, 2505, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_183 :
    ltS21_boxOk 6 ⟨2505, 2507, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_184 :
    ltS21_boxOk 6 ⟨2507, 2509, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_185 :
    ltS21_boxOk 6 ⟨2509, 2511, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_186 :
    ltS21_boxOk 6 ⟨2511, 2513, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_187 :
    ltS21_boxOk 6 ⟨2513, 2515, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_188 :
    ltS21_boxOk 6 ⟨2515, 2517, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_189 :
    ltS21_boxOk 6 ⟨2517, 2519, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_190 :
    ltS21_boxOk 6 ⟨2519, 2521, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_191 :
    ltS21_boxOk 6 ⟨2521, 2523, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_192 :
    ltS21_boxOk 6 ⟨2523, 2525, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_193 :
    ltS21_boxOk 6 ⟨2525, 2527, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_194 :
    ltS21_boxOk 6 ⟨2527, 2529, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_195 :
    ltS21_boxOk 6 ⟨2529, 2531, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_196 :
    ltS21_boxOk 6 ⟨2531, 2533, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_197 :
    ltS21_boxOk 6 ⟨2533, 2535, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_198 :
    ltS21_boxOk 6 ⟨2535, 2537, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_199 :
    ltS21_boxOk 6 ⟨2537, 2539, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_200 :
    ltS21_boxOk 6 ⟨2539, 2541, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_201 :
    ltS21_boxOk 6 ⟨2541, 2543, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_202 :
    ltS21_boxOk 6 ⟨2543, 2545, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_203 :
    ltS21_boxOk 6 ⟨2545, 2547, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_204 :
    ltS21_boxOk 6 ⟨2547, 2549, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_205 :
    ltS21_boxOk 6 ⟨2549, 2551, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_206 :
    ltS21_boxOk 6 ⟨2551, 2553, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_207 :
    ltS21_boxOk 6 ⟨2553, 2555, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_208 :
    ltS21_boxOk 6 ⟨2555, 2557, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_209 :
    ltS21_boxOk 6 ⟨2557, 2559, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_210 :
    ltS21_boxOk 6 ⟨2559, 2561, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_211 :
    ltS21_boxOk 6 ⟨2561, 2563, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_212 :
    ltS21_boxOk 6 ⟨2563, 2565, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_213 :
    ltS21_boxOk 6 ⟨2565, 2567, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_214 :
    ltS21_boxOk 6 ⟨2567, 2569, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_215 :
    ltS21_boxOk 6 ⟨2569, 2571, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_216 :
    ltS21_boxOk 6 ⟨2571, 2573, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_217 :
    ltS21_boxOk 6 ⟨2573, 2575, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_218 :
    ltS21_boxOk 6 ⟨2575, 2579, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_219 :
    ltS21_boxOk 6 ⟨2579, 2583, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_220 :
    ltS21_boxOk 6 ⟨2583, 2587, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_221 :
    ltS21_boxOk 6 ⟨2587, 2591, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_222 :
    ltS21_boxOk 6 ⟨2591, 2595, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_223 :
    ltS21_boxOk 6 ⟨2595, 2599, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_224 :
    ltS21_boxOk 6 ⟨2599, 2603, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_225 :
    ltS21_boxOk 6 ⟨2603, 2607, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_226 :
    ltS21_boxOk 6 ⟨2607, 2611, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_227 :
    ltS21_boxOk 6 ⟨2611, 2615, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_228 :
    ltS21_boxOk 6 ⟨2615, 2619, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_229 :
    ltS21_boxOk 6 ⟨2619, 2623, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_230 :
    ltS21_boxOk 6 ⟨2623, 2627, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_231 :
    ltS21_boxOk 6 ⟨2627, 2631, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_232 :
    ltS21_boxOk 6 ⟨2631, 2635, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_233 :
    ltS21_boxOk 6 ⟨2635, 2639, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_234 :
    ltS21_boxOk 6 ⟨2639, 2643, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_235 :
    ltS21_boxOk 6 ⟨2643, 2647, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_236 :
    ltS21_boxOk 6 ⟨2647, 2651, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_237 :
    ltS21_boxOk 6 ⟨2651, 2655, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_238 :
    ltS21_boxOk 6 ⟨2655, 2659, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_239 :
    ltS21_boxOk 6 ⟨2659, 2663, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_240 :
    ltS21_boxOk 6 ⟨2663, 2667, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_241 :
    ltS21_boxOk 6 ⟨2667, 2671, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_242 :
    ltS21_boxOk 6 ⟨2671, 2675, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_243 :
    ltS21_boxOk 6 ⟨2675, 2679, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_244 :
    ltS21_boxOk 6 ⟨2679, 2683, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_245 :
    ltS21_boxOk 6 ⟨2683, 2687, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_246 :
    ltS21_boxOk 6 ⟨2687, 2691, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_247 :
    ltS21_boxOk 6 ⟨2691, 2695, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_248 :
    ltS21_boxOk 6 ⟨2695, 2699, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_249 :
    ltS21_boxOk 6 ⟨2699, 2703, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_250 :
    ltS21_boxOk 6 ⟨2703, 2707, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_251 :
    ltS21_boxOk 6 ⟨2707, 2711, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_252 :
    ltS21_boxOk 6 ⟨2711, 2715, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_253 :
    ltS21_boxOk 6 ⟨2715, 2723, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_254 :
    ltS21_boxOk 6 ⟨2723, 2731, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_255 :
    ltS21_boxOk 6 ⟨2731, 2739, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_256 :
    ltS21_boxOk 6 ⟨2739, 2747, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_257 :
    ltS21_boxOk 6 ⟨2747, 2755, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_258 :
    ltS21_boxOk 6 ⟨2755, 2763, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_259 :
    ltS21_boxOk 6 ⟨2763, 2771, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_260 :
    ltS21_boxOk 6 ⟨2771, 2779, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_261 :
    ltS21_boxOk 6 ⟨2779, 2787, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_262 :
    ltS21_boxOk 6 ⟨2787, 2795, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_263 :
    ltS21_boxOk 6 ⟨2795, 2803, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_264 :
    ltS21_boxOk 6 ⟨2803, 2811, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_265 :
    ltS21_boxOk 6 ⟨2811, 2819, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_266 :
    ltS21_boxOk 6 ⟨2819, 2827, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_267 :
    ltS21_boxOk 6 ⟨2827, 2835, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_268 :
    ltS21_boxOk 6 ⟨2835, 2843, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_269 :
    ltS21_boxOk 6 ⟨2843, 2851, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_270 :
    ltS21_boxOk 6 ⟨2851, 2859, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_271 :
    ltS21_boxOk 6 ⟨2859, 2867, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_272 :
    ltS21_boxOk 6 ⟨2867, 2875, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_273 :
    ltS21_boxOk 6 ⟨2875, 2883, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_274 :
    ltS21_boxOk 6 ⟨2883, 2891, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_275 :
    ltS21_boxOk 6 ⟨2891, 2899, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_276 :
    ltS21_boxOk 6 ⟨2899, 2907, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_277 :
    ltS21_boxOk 6 ⟨2907, 2915, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_278 :
    ltS21_boxOk 6 ⟨2915, 2923, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_279 :
    ltS21_boxOk 6 ⟨2923, 2931, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_280 :
    ltS21_boxOk 6 ⟨2931, 2939, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_281 :
    ltS21_boxOk 6 ⟨2939, 2947, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_282 :
    ltS21_boxOk 6 ⟨2947, 2955, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_283 :
    ltS21_boxOk 6 ⟨2955, 2963, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_284 :
    ltS21_boxOk 6 ⟨2963, 2971, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_285 :
    ltS21_boxOk 6 ⟨2971, 2979, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_286 :
    ltS21_boxOk 6 ⟨2979, 2987, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_287 :
    ltS21_boxOk 6 ⟨2987, 2995, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_288 :
    ltS21_boxOk 6 ⟨2995, 3003, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_289 :
    ltS21_boxOk 6 ⟨3003, 3011, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_290 :
    ltS21_boxOk 6 ⟨3011, 3019, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_291 :
    ltS21_boxOk 6 ⟨3019, 3027, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_292 :
    ltS21_boxOk 6 ⟨3027, 3043, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_293 :
    ltS21_boxOk 6 ⟨3043, 3059, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_294 :
    ltS21_boxOk 6 ⟨3059, 3075, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_295 :
    ltS21_boxOk 6 ⟨3075, 3091, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_296 :
    ltS21_boxOk 6 ⟨3091, 3107, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_297 :
    ltS21_boxOk 6 ⟨3107, 3123, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_298 :
    ltS21_boxOk 6 ⟨3123, 3139, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_299 :
    ltS21_boxOk 6 ⟨3139, 3155, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_300 :
    ltS21_boxOk 6 ⟨3155, 3171, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_301 :
    ltS21_boxOk 6 ⟨3171, 3187, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_302 :
    ltS21_boxOk 6 ⟨3187, 3203, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_303 :
    ltS21_boxOk 6 ⟨3203, 3219, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_304 :
    ltS21_boxOk 6 ⟨3219, 3235, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_305 :
    ltS21_boxOk 6 ⟨3235, 3251, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_306 :
    ltS21_boxOk 6 ⟨3251, 3267, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_307 :
    ltS21_boxOk 6 ⟨3267, 3283, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_308 :
    ltS21_boxOk 6 ⟨3283, 3299, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_309 :
    ltS21_boxOk 6 ⟨3299, 3315, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_310 :
    ltS21_boxOk 6 ⟨3315, 3331, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_311 :
    ltS21_boxOk 6 ⟨3331, 3347, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_312 :
    ltS21_boxOk 6 ⟨3347, 3363, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_313 :
    ltS21_boxOk 6 ⟨3363, 3379, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_314 :
    ltS21_boxOk 6 ⟨3379, 3395, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_315 :
    ltS21_boxOk 6 ⟨3395, 3411, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_316 :
    ltS21_boxOk 6 ⟨3411, 3427, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_317 :
    ltS21_boxOk 6 ⟨3427, 3443, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_318 :
    ltS21_boxOk 6 ⟨3443, 3459, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_319 :
    ltS21_boxOk 6 ⟨3459, 3475, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_320 :
    ltS21_boxOk 6 ⟨3475, 3491, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_321 :
    ltS21_boxOk 6 ⟨3491, 3507, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_322 :
    ltS21_boxOk 6 ⟨3507, 3523, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_323 :
    ltS21_boxOk 6 ⟨3523, 3539, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_324 :
    ltS21_boxOk 6 ⟨3539, 3555, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_325 :
    ltS21_boxOk 6 ⟨3555, 3571, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_326 :
    ltS21_boxOk 6 ⟨3571, 3603, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_327 :
    ltS21_boxOk 6 ⟨3603, 3635, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_328 :
    ltS21_boxOk 6 ⟨3635, 3667, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_329 :
    ltS21_boxOk 6 ⟨3667, 3699, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_330 :
    ltS21_boxOk 6 ⟨3699, 3731, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_331 :
    ltS21_boxOk 6 ⟨3731, 3763, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_332 :
    ltS21_boxOk 6 ⟨3763, 3795, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_333 :
    ltS21_boxOk 6 ⟨3795, 3827, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_334 :
    ltS21_boxOk 6 ⟨3827, 3859, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_335 :
    ltS21_boxOk 6 ⟨3859, 3891, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_336 :
    ltS21_boxOk 6 ⟨3891, 3923, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_337 :
    ltS21_boxOk 6 ⟨3923, 3955, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_338 :
    ltS21_boxOk 6 ⟨3955, 3987, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_339 :
    ltS21_boxOk 6 ⟨3987, 4019, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_340 :
    ltS21_boxOk 6 ⟨4019, 4051, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_341 :
    ltS21_boxOk 6 ⟨4051, 4083, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_342 :
    ltS21_boxOk 6 ⟨4083, 4115, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_343 :
    ltS21_boxOk 6 ⟨4115, 4147, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_344 :
    ltS21_boxOk 6 ⟨4147, 4179, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_345 :
    ltS21_boxOk 6 ⟨4179, 4211, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_346 :
    ltS21_boxOk 6 ⟨4211, 4243, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_347 :
    ltS21_boxOk 6 ⟨4243, 4275, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_348 :
    ltS21_boxOk 6 ⟨4275, 4307, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_349 :
    ltS21_boxOk 6 ⟨4307, 4339, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_350 :
    ltS21_boxOk 6 ⟨4339, 4371, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_351 :
    ltS21_boxOk 6 ⟨4371, 4403, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_352 :
    ltS21_boxOk 6 ⟨4403, 4435, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_353 :
    ltS21_boxOk 6 ⟨4435, 4499, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_354 :
    ltS21_boxOk 6 ⟨4499, 4563, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_355 :
    ltS21_boxOk 6 ⟨4563, 4627, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_356 :
    ltS21_boxOk 6 ⟨4627, 4691, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_357 :
    ltS21_boxOk 6 ⟨4691, 4755, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_358 :
    ltS21_boxOk 6 ⟨4755, 4819, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_359 :
    ltS21_boxOk 6 ⟨4819, 4883, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_360 :
    ltS21_boxOk 6 ⟨4883, 4947, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_361 :
    ltS21_boxOk 6 ⟨4947, 5011, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_362 :
    ltS21_boxOk 6 ⟨5011, 5075, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_363 :
    ltS21_boxOk 6 ⟨5075, 5139, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_364 :
    ltS21_boxOk 6 ⟨5139, 5203, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_365 :
    ltS21_boxOk 6 ⟨5203, 5267, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_366 :
    ltS21_boxOk 6 ⟨5267, 5331, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_367 :
    ltS21_boxOk 6 ⟨5331, 5395, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_368 :
    ltS21_boxOk 6 ⟨5395, 5459, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_369 :
    ltS21_boxOk 6 ⟨5459, 5523, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_370 :
    ltS21_boxOk 6 ⟨5523, 5587, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_371 :
    ltS21_boxOk 6 ⟨5587, 5651, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_372 :
    ltS21_boxOk 6 ⟨5651, 5715, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_373 :
    ltS21_boxOk 6 ⟨5715, 5779, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_374 :
    ltS21_boxOk 6 ⟨5779, 5843, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_375 :
    ltS21_boxOk 6 ⟨5843, 5907, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_376 :
    ltS21_boxOk 6 ⟨5907, 6035, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_377 :
    ltS21_boxOk 6 ⟨6035, 6163, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_378 :
    ltS21_boxOk 6 ⟨6163, 6291, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_379 :
    ltS21_boxOk 6 ⟨6291, 6419, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_380 :
    ltS21_boxOk 6 ⟨6419, 6547, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_381 :
    ltS21_boxOk 6 ⟨6547, 6675, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_382 :
    ltS21_boxOk 6 ⟨6675, 6803, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_383 :
    ltS21_boxOk 6 ⟨6803, 6931, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_384 :
    ltS21_boxOk 6 ⟨6931, 7059, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_385 :
    ltS21_boxOk 6 ⟨7059, 7187, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_386 :
    ltS21_boxOk 6 ⟨7187, 7315, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_387 :
    ltS21_boxOk 6 ⟨7315, 7443, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_388 :
    ltS21_boxOk 6 ⟨7443, 7571, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_389 :
    ltS21_boxOk 6 ⟨7571, 7699, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_390 :
    ltS21_boxOk 6 ⟨7699, 7827, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_391 :
    ltS21_boxOk 6 ⟨7827, 7955, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_392 :
    ltS21_boxOk 6 ⟨7955, 8083, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_393 :
    ltS21_boxOk 6 ⟨8083, 8211, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_394 :
    ltS21_boxOk 6 ⟨8211, 8339, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_395 :
    ltS21_boxOk 6 ⟨8339, 8467, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_396 :
    ltS21_boxOk 6 ⟨8467, 8595, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_397 :
    ltS21_boxOk 6 ⟨8595, 8851, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_398 :
    ltS21_boxOk 6 ⟨8851, 9107, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_399 :
    ltS21_boxOk 6 ⟨9107, 9363, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_400 :
    ltS21_boxOk 6 ⟨9363, 9619, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_401 :
    ltS21_boxOk 6 ⟨9619, 9875, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_402 :
    ltS21_boxOk 6 ⟨9875, 10131, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_403 :
    ltS21_boxOk 6 ⟨10131, 10387, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_404 :
    ltS21_boxOk 6 ⟨10387, 10643, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_405 :
    ltS21_boxOk 6 ⟨10643, 10899, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_406 :
    ltS21_boxOk 6 ⟨10899, 11155, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_407 :
    ltS21_boxOk 6 ⟨11155, 11411, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_408 :
    ltS21_boxOk 6 ⟨11411, 11667, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_409 :
    ltS21_boxOk 6 ⟨11667, 11923, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_410 :
    ltS21_boxOk 6 ⟨11923, 12179, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_411 :
    ltS21_boxOk 6 ⟨12179, 12435, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_412 :
    ltS21_boxOk 6 ⟨12435, 12691, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_413 :
    ltS21_boxOk 6 ⟨12691, 12947, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_414 :
    ltS21_boxOk 6 ⟨12947, 13203, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_415 :
    ltS21_boxOk 6 ⟨13203, 13459, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_416 :
    ltS21_boxOk 6 ⟨13459, 13715, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_417 :
    ltS21_boxOk 6 ⟨13715, 13971, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_418 :
    ltS21_boxOk 6 ⟨13971, 14483, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_419 :
    ltS21_boxOk 6 ⟨28966, 29843, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_420 :
    ltS21_boxOk 6 ⟨29843, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      1967 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      7 1 (ltS21_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_59 <|
  hr
private theorem ltS21_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      2335 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      1967 256 (ltS21_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_119 <|
  hr
private theorem ltS21_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      2499 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      2335 256 (ltS21_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_179 <|
  hr
private theorem ltS21_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      2663 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      2499 256 (ltS21_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_239 <|
  hr
private theorem ltS21_sp6_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      3155 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      2663 256 (ltS21_sp6_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_299 <|
  hr
private theorem ltS21_sp6_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      4883 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      3155 256 (ltS21_sp6_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_359 <|
  hr
private theorem ltS21_sp6_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      29843 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      4883 256 (ltS21_sp6_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_419 <|
  hr
private theorem ltS21_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      29843 512 ltS21_sp6_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp6_420 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS21_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      6 60 1
      7 1 ltS21_sp6_boxes = true :=
  ltS21_sp6_ok_s0 <|
  ltS21_sp6_ok_s1 <|
  ltS21_sp6_ok_s2 <|
  ltS21_sp6_ok_s3 <|
  ltS21_sp6_ok_s4 <|
  ltS21_sp6_ok_s5 <|
  ltS21_sp6_ok_s6 <|
  ltS21_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
