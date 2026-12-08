/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 2 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp6_0 :
    ltS20_boxOk 6 ⟨1792, 1793, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_1 :
    ltS20_boxOk 6 ⟨1793, 1794, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_2 :
    ltS20_boxOk 6 ⟨1794, 1795, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_3 :
    ltS20_boxOk 6 ⟨1795, 1796, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_4 :
    ltS20_boxOk 6 ⟨1796, 1797, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_5 :
    ltS20_boxOk 6 ⟨1797, 1798, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_6 :
    ltS20_boxOk 6 ⟨1798, 1799, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_7 :
    ltS20_boxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_8 :
    ltS20_boxOk 6 ⟨1800, 1801, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_9 :
    ltS20_boxOk 6 ⟨1801, 1802, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_10 :
    ltS20_boxOk 6 ⟨1802, 1803, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_11 :
    ltS20_boxOk 6 ⟨1803, 1804, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_12 :
    ltS20_boxOk 6 ⟨1804, 1805, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_13 :
    ltS20_boxOk 6 ⟨1805, 1806, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_14 :
    ltS20_boxOk 6 ⟨1806, 1807, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_15 :
    ltS20_boxOk 6 ⟨1807, 1809, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_16 :
    ltS20_boxOk 6 ⟨1809, 1811, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_17 :
    ltS20_boxOk 6 ⟨1811, 1813, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_18 :
    ltS20_boxOk 6 ⟨1813, 1815, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_19 :
    ltS20_boxOk 6 ⟨1815, 1817, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_20 :
    ltS20_boxOk 6 ⟨1817, 1819, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_21 :
    ltS20_boxOk 6 ⟨1819, 1821, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_22 :
    ltS20_boxOk 6 ⟨1821, 1823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_23 :
    ltS20_boxOk 6 ⟨1823, 1825, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_24 :
    ltS20_boxOk 6 ⟨1825, 1827, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_25 :
    ltS20_boxOk 6 ⟨1827, 1829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_26 :
    ltS20_boxOk 6 ⟨1829, 1831, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_27 :
    ltS20_boxOk 6 ⟨1831, 1833, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_28 :
    ltS20_boxOk 6 ⟨1833, 1835, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_29 :
    ltS20_boxOk 6 ⟨1835, 1839, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_30 :
    ltS20_boxOk 6 ⟨1839, 1843, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_31 :
    ltS20_boxOk 6 ⟨1843, 1847, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_32 :
    ltS20_boxOk 6 ⟨1847, 1851, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_33 :
    ltS20_boxOk 6 ⟨1851, 1855, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_34 :
    ltS20_boxOk 6 ⟨1855, 1859, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_35 :
    ltS20_boxOk 6 ⟨1859, 1863, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_36 :
    ltS20_boxOk 6 ⟨1863, 1867, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_37 :
    ltS20_boxOk 6 ⟨1867, 1871, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_38 :
    ltS20_boxOk 6 ⟨1871, 1875, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_39 :
    ltS20_boxOk 6 ⟨1875, 1879, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_40 :
    ltS20_boxOk 6 ⟨1879, 1883, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_41 :
    ltS20_boxOk 6 ⟨1883, 1887, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_42 :
    ltS20_boxOk 6 ⟨1887, 1891, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_43 :
    ltS20_boxOk 6 ⟨1891, 1895, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_44 :
    ltS20_boxOk 6 ⟨1895, 1899, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_45 :
    ltS20_boxOk 6 ⟨1899, 1903, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_46 :
    ltS20_boxOk 6 ⟨1903, 1907, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_47 :
    ltS20_boxOk 6 ⟨1907, 1911, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_48 :
    ltS20_boxOk 6 ⟨1911, 1915, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_49 :
    ltS20_boxOk 6 ⟨1915, 1919, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_50 :
    ltS20_boxOk 6 ⟨1919, 1923, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_51 :
    ltS20_boxOk 6 ⟨1923, 1927, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_52 :
    ltS20_boxOk 6 ⟨1927, 1931, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_53 :
    ltS20_boxOk 6 ⟨1931, 1935, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_54 :
    ltS20_boxOk 6 ⟨1935, 1939, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_55 :
    ltS20_boxOk 6 ⟨1939, 1943, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_56 :
    ltS20_boxOk 6 ⟨1943, 1947, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_57 :
    ltS20_boxOk 6 ⟨1947, 1951, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_58 :
    ltS20_boxOk 6 ⟨1951, 1959, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_59 :
    ltS20_boxOk 6 ⟨1959, 1967, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_60 :
    ltS20_boxOk 6 ⟨1967, 1975, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_61 :
    ltS20_boxOk 6 ⟨1975, 1983, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_62 :
    ltS20_boxOk 6 ⟨1983, 1991, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_63 :
    ltS20_boxOk 6 ⟨1991, 1999, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_64 :
    ltS20_boxOk 6 ⟨1999, 2007, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_65 :
    ltS20_boxOk 6 ⟨2007, 2015, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_66 :
    ltS20_boxOk 6 ⟨2015, 2023, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_67 :
    ltS20_boxOk 6 ⟨2023, 2031, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_68 :
    ltS20_boxOk 6 ⟨2031, 2039, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_69 :
    ltS20_boxOk 6 ⟨2039, 2047, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_70 :
    ltS20_boxOk 6 ⟨2047, 2055, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_71 :
    ltS20_boxOk 6 ⟨2055, 2063, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_72 :
    ltS20_boxOk 6 ⟨2063, 2071, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_73 :
    ltS20_boxOk 6 ⟨2071, 2079, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_74 :
    ltS20_boxOk 6 ⟨2079, 2087, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_75 :
    ltS20_boxOk 6 ⟨2087, 2095, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_76 :
    ltS20_boxOk 6 ⟨2095, 2103, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_77 :
    ltS20_boxOk 6 ⟨2103, 2111, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_78 :
    ltS20_boxOk 6 ⟨2111, 2119, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_79 :
    ltS20_boxOk 6 ⟨2119, 2127, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_80 :
    ltS20_boxOk 6 ⟨2127, 2135, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_81 :
    ltS20_boxOk 6 ⟨2135, 2143, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_82 :
    ltS20_boxOk 6 ⟨2143, 2151, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_83 :
    ltS20_boxOk 6 ⟨2151, 2159, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_84 :
    ltS20_boxOk 6 ⟨2159, 2167, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_85 :
    ltS20_boxOk 6 ⟨2167, 2175, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_86 :
    ltS20_boxOk 6 ⟨2175, 2183, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_87 :
    ltS20_boxOk 6 ⟨2183, 2191, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_88 :
    ltS20_boxOk 6 ⟨2191, 2199, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_89 :
    ltS20_boxOk 6 ⟨2199, 2207, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_90 :
    ltS20_boxOk 6 ⟨2207, 2215, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_91 :
    ltS20_boxOk 6 ⟨2215, 2223, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_92 :
    ltS20_boxOk 6 ⟨2223, 2227, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_93 :
    ltS20_boxOk 6 ⟨2227, 2231, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_94 :
    ltS20_boxOk 6 ⟨2231, 2235, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_95 :
    ltS20_boxOk 6 ⟨2235, 2239, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_96 :
    ltS20_boxOk 6 ⟨2239, 2243, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_97 :
    ltS20_boxOk 6 ⟨2243, 2247, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_98 :
    ltS20_boxOk 6 ⟨2247, 2251, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_99 :
    ltS20_boxOk 6 ⟨2251, 2255, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_100 :
    ltS20_boxOk 6 ⟨2255, 2259, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_101 :
    ltS20_boxOk 6 ⟨2259, 2263, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_102 :
    ltS20_boxOk 6 ⟨2263, 2267, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_103 :
    ltS20_boxOk 6 ⟨2267, 2271, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_104 :
    ltS20_boxOk 6 ⟨2271, 2275, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_105 :
    ltS20_boxOk 6 ⟨2275, 2279, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_106 :
    ltS20_boxOk 6 ⟨2279, 2283, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_107 :
    ltS20_boxOk 6 ⟨2283, 2287, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_108 :
    ltS20_boxOk 6 ⟨2287, 2291, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_109 :
    ltS20_boxOk 6 ⟨2291, 2295, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_110 :
    ltS20_boxOk 6 ⟨2295, 2299, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_111 :
    ltS20_boxOk 6 ⟨2299, 2303, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_112 :
    ltS20_boxOk 6 ⟨2303, 2307, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_113 :
    ltS20_boxOk 6 ⟨2307, 2311, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_114 :
    ltS20_boxOk 6 ⟨2311, 2315, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_115 :
    ltS20_boxOk 6 ⟨2315, 2319, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_116 :
    ltS20_boxOk 6 ⟨2319, 2323, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_117 :
    ltS20_boxOk 6 ⟨2323, 2327, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_118 :
    ltS20_boxOk 6 ⟨2327, 2331, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_119 :
    ltS20_boxOk 6 ⟨2331, 2335, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_120 :
    ltS20_boxOk 6 ⟨2335, 2339, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_121 :
    ltS20_boxOk 6 ⟨2339, 2343, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_122 :
    ltS20_boxOk 6 ⟨2343, 2347, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_123 :
    ltS20_boxOk 6 ⟨2347, 2351, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_124 :
    ltS20_boxOk 6 ⟨2351, 2355, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_125 :
    ltS20_boxOk 6 ⟨2355, 2359, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_126 :
    ltS20_boxOk 6 ⟨2359, 2363, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_127 :
    ltS20_boxOk 6 ⟨2363, 2367, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_128 :
    ltS20_boxOk 6 ⟨2367, 2371, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_129 :
    ltS20_boxOk 6 ⟨2371, 2375, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_130 :
    ltS20_boxOk 6 ⟨2375, 2379, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_131 :
    ltS20_boxOk 6 ⟨2379, 2383, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_132 :
    ltS20_boxOk 6 ⟨2383, 2387, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_133 :
    ltS20_boxOk 6 ⟨2387, 2391, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_134 :
    ltS20_boxOk 6 ⟨2391, 2395, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_135 :
    ltS20_boxOk 6 ⟨2395, 2399, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_136 :
    ltS20_boxOk 6 ⟨2399, 2403, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_137 :
    ltS20_boxOk 6 ⟨2403, 2407, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_138 :
    ltS20_boxOk 6 ⟨2407, 2411, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_139 :
    ltS20_boxOk 6 ⟨2411, 2415, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_140 :
    ltS20_boxOk 6 ⟨2415, 2419, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_141 :
    ltS20_boxOk 6 ⟨2419, 2423, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_142 :
    ltS20_boxOk 6 ⟨2423, 2425, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_143 :
    ltS20_boxOk 6 ⟨2425, 2427, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_144 :
    ltS20_boxOk 6 ⟨2427, 2429, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_145 :
    ltS20_boxOk 6 ⟨2429, 2431, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_146 :
    ltS20_boxOk 6 ⟨2431, 2433, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_147 :
    ltS20_boxOk 6 ⟨2433, 2435, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_148 :
    ltS20_boxOk 6 ⟨2435, 2437, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_149 :
    ltS20_boxOk 6 ⟨2437, 2439, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_150 :
    ltS20_boxOk 6 ⟨2439, 2441, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_151 :
    ltS20_boxOk 6 ⟨2441, 2443, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_152 :
    ltS20_boxOk 6 ⟨2443, 2445, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_153 :
    ltS20_boxOk 6 ⟨2445, 2447, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_154 :
    ltS20_boxOk 6 ⟨2447, 2449, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_155 :
    ltS20_boxOk 6 ⟨2449, 2451, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_156 :
    ltS20_boxOk 6 ⟨2451, 2453, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_157 :
    ltS20_boxOk 6 ⟨2453, 2455, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_158 :
    ltS20_boxOk 6 ⟨2455, 2457, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_159 :
    ltS20_boxOk 6 ⟨2457, 2459, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_160 :
    ltS20_boxOk 6 ⟨2459, 2461, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_161 :
    ltS20_boxOk 6 ⟨2461, 2463, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_162 :
    ltS20_boxOk 6 ⟨2463, 2465, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_163 :
    ltS20_boxOk 6 ⟨2465, 2467, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_164 :
    ltS20_boxOk 6 ⟨2467, 2469, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_165 :
    ltS20_boxOk 6 ⟨2469, 2471, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_166 :
    ltS20_boxOk 6 ⟨2471, 2473, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_167 :
    ltS20_boxOk 6 ⟨2473, 2475, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_168 :
    ltS20_boxOk 6 ⟨2475, 2477, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_169 :
    ltS20_boxOk 6 ⟨2477, 2479, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_170 :
    ltS20_boxOk 6 ⟨2479, 2481, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_171 :
    ltS20_boxOk 6 ⟨2481, 2483, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_172 :
    ltS20_boxOk 6 ⟨2483, 2485, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_173 :
    ltS20_boxOk 6 ⟨2485, 2487, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_174 :
    ltS20_boxOk 6 ⟨2487, 2489, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_175 :
    ltS20_boxOk 6 ⟨2489, 2491, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_176 :
    ltS20_boxOk 6 ⟨2491, 2493, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_177 :
    ltS20_boxOk 6 ⟨2493, 2495, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_178 :
    ltS20_boxOk 6 ⟨2495, 2497, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_179 :
    ltS20_boxOk 6 ⟨2497, 2499, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_180 :
    ltS20_boxOk 6 ⟨2499, 2501, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_181 :
    ltS20_boxOk 6 ⟨2501, 2503, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_182 :
    ltS20_boxOk 6 ⟨2503, 2505, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_183 :
    ltS20_boxOk 6 ⟨2505, 2507, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_184 :
    ltS20_boxOk 6 ⟨2507, 2509, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_185 :
    ltS20_boxOk 6 ⟨2509, 2511, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_186 :
    ltS20_boxOk 6 ⟨2511, 2513, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_187 :
    ltS20_boxOk 6 ⟨2513, 2515, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_188 :
    ltS20_boxOk 6 ⟨2515, 2517, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_189 :
    ltS20_boxOk 6 ⟨2517, 2519, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_190 :
    ltS20_boxOk 6 ⟨2519, 2521, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_191 :
    ltS20_boxOk 6 ⟨2521, 2523, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_192 :
    ltS20_boxOk 6 ⟨2523, 2525, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_193 :
    ltS20_boxOk 6 ⟨2525, 2527, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_194 :
    ltS20_boxOk 6 ⟨2527, 2529, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_195 :
    ltS20_boxOk 6 ⟨2529, 2531, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_196 :
    ltS20_boxOk 6 ⟨2531, 2533, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_197 :
    ltS20_boxOk 6 ⟨2533, 2535, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_198 :
    ltS20_boxOk 6 ⟨2535, 2537, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_199 :
    ltS20_boxOk 6 ⟨2537, 2539, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_200 :
    ltS20_boxOk 6 ⟨2539, 2541, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_201 :
    ltS20_boxOk 6 ⟨2541, 2543, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_202 :
    ltS20_boxOk 6 ⟨2543, 2545, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_203 :
    ltS20_boxOk 6 ⟨2545, 2547, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_204 :
    ltS20_boxOk 6 ⟨2547, 2549, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_205 :
    ltS20_boxOk 6 ⟨2549, 2551, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_206 :
    ltS20_boxOk 6 ⟨2551, 2553, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_207 :
    ltS20_boxOk 6 ⟨2553, 2555, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_208 :
    ltS20_boxOk 6 ⟨2555, 2557, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_209 :
    ltS20_boxOk 6 ⟨2557, 2559, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_210 :
    ltS20_boxOk 6 ⟨2559, 2561, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_211 :
    ltS20_boxOk 6 ⟨2561, 2563, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_212 :
    ltS20_boxOk 6 ⟨2563, 2565, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_213 :
    ltS20_boxOk 6 ⟨2565, 2567, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_214 :
    ltS20_boxOk 6 ⟨2567, 2569, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_215 :
    ltS20_boxOk 6 ⟨2569, 2571, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_216 :
    ltS20_boxOk 6 ⟨2571, 2573, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_217 :
    ltS20_boxOk 6 ⟨2573, 2577, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_218 :
    ltS20_boxOk 6 ⟨2577, 2581, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_219 :
    ltS20_boxOk 6 ⟨2581, 2585, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_220 :
    ltS20_boxOk 6 ⟨2585, 2589, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_221 :
    ltS20_boxOk 6 ⟨2589, 2593, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_222 :
    ltS20_boxOk 6 ⟨2593, 2597, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_223 :
    ltS20_boxOk 6 ⟨2597, 2601, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_224 :
    ltS20_boxOk 6 ⟨2601, 2605, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_225 :
    ltS20_boxOk 6 ⟨2605, 2609, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_226 :
    ltS20_boxOk 6 ⟨2609, 2613, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_227 :
    ltS20_boxOk 6 ⟨2613, 2617, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_228 :
    ltS20_boxOk 6 ⟨2617, 2621, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_229 :
    ltS20_boxOk 6 ⟨2621, 2625, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_230 :
    ltS20_boxOk 6 ⟨2625, 2629, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_231 :
    ltS20_boxOk 6 ⟨2629, 2633, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_232 :
    ltS20_boxOk 6 ⟨2633, 2637, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_233 :
    ltS20_boxOk 6 ⟨2637, 2641, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_234 :
    ltS20_boxOk 6 ⟨2641, 2645, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_235 :
    ltS20_boxOk 6 ⟨2645, 2649, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_236 :
    ltS20_boxOk 6 ⟨2649, 2653, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_237 :
    ltS20_boxOk 6 ⟨2653, 2657, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_238 :
    ltS20_boxOk 6 ⟨2657, 2661, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_239 :
    ltS20_boxOk 6 ⟨2661, 2665, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_240 :
    ltS20_boxOk 6 ⟨2665, 2669, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_241 :
    ltS20_boxOk 6 ⟨2669, 2673, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_242 :
    ltS20_boxOk 6 ⟨2673, 2677, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_243 :
    ltS20_boxOk 6 ⟨2677, 2681, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_244 :
    ltS20_boxOk 6 ⟨2681, 2685, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_245 :
    ltS20_boxOk 6 ⟨2685, 2689, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_246 :
    ltS20_boxOk 6 ⟨2689, 2693, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_247 :
    ltS20_boxOk 6 ⟨2693, 2697, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_248 :
    ltS20_boxOk 6 ⟨2697, 2701, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_249 :
    ltS20_boxOk 6 ⟨2701, 2705, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_250 :
    ltS20_boxOk 6 ⟨2705, 2709, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_251 :
    ltS20_boxOk 6 ⟨2709, 2713, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_252 :
    ltS20_boxOk 6 ⟨2713, 2721, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_253 :
    ltS20_boxOk 6 ⟨2721, 2729, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_254 :
    ltS20_boxOk 6 ⟨2729, 2737, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_255 :
    ltS20_boxOk 6 ⟨2737, 2745, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_256 :
    ltS20_boxOk 6 ⟨2745, 2753, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_257 :
    ltS20_boxOk 6 ⟨2753, 2761, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_258 :
    ltS20_boxOk 6 ⟨2761, 2769, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_259 :
    ltS20_boxOk 6 ⟨2769, 2777, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_260 :
    ltS20_boxOk 6 ⟨2777, 2785, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_261 :
    ltS20_boxOk 6 ⟨2785, 2793, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_262 :
    ltS20_boxOk 6 ⟨2793, 2801, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_263 :
    ltS20_boxOk 6 ⟨2801, 2809, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_264 :
    ltS20_boxOk 6 ⟨2809, 2817, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_265 :
    ltS20_boxOk 6 ⟨2817, 2825, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_266 :
    ltS20_boxOk 6 ⟨2825, 2833, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_267 :
    ltS20_boxOk 6 ⟨2833, 2841, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_268 :
    ltS20_boxOk 6 ⟨2841, 2849, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_269 :
    ltS20_boxOk 6 ⟨2849, 2857, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_270 :
    ltS20_boxOk 6 ⟨2857, 2865, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_271 :
    ltS20_boxOk 6 ⟨2865, 2873, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_272 :
    ltS20_boxOk 6 ⟨2873, 2881, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_273 :
    ltS20_boxOk 6 ⟨2881, 2889, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_274 :
    ltS20_boxOk 6 ⟨2889, 2897, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_275 :
    ltS20_boxOk 6 ⟨2897, 2905, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_276 :
    ltS20_boxOk 6 ⟨2905, 2913, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_277 :
    ltS20_boxOk 6 ⟨2913, 2921, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_278 :
    ltS20_boxOk 6 ⟨2921, 2929, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_279 :
    ltS20_boxOk 6 ⟨2929, 2937, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_280 :
    ltS20_boxOk 6 ⟨2937, 2945, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_281 :
    ltS20_boxOk 6 ⟨2945, 2953, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_282 :
    ltS20_boxOk 6 ⟨2953, 2961, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_283 :
    ltS20_boxOk 6 ⟨2961, 2969, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_284 :
    ltS20_boxOk 6 ⟨2969, 2977, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_285 :
    ltS20_boxOk 6 ⟨2977, 2985, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_286 :
    ltS20_boxOk 6 ⟨2985, 2993, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_287 :
    ltS20_boxOk 6 ⟨2993, 3001, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_288 :
    ltS20_boxOk 6 ⟨3001, 3009, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_289 :
    ltS20_boxOk 6 ⟨3009, 3017, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_290 :
    ltS20_boxOk 6 ⟨3017, 3025, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_291 :
    ltS20_boxOk 6 ⟨3025, 3041, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_292 :
    ltS20_boxOk 6 ⟨3041, 3057, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_293 :
    ltS20_boxOk 6 ⟨3057, 3073, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_294 :
    ltS20_boxOk 6 ⟨3073, 3089, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_295 :
    ltS20_boxOk 6 ⟨3089, 3105, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_296 :
    ltS20_boxOk 6 ⟨3105, 3121, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_297 :
    ltS20_boxOk 6 ⟨3121, 3137, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_298 :
    ltS20_boxOk 6 ⟨3137, 3153, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_299 :
    ltS20_boxOk 6 ⟨3153, 3169, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_300 :
    ltS20_boxOk 6 ⟨3169, 3185, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_301 :
    ltS20_boxOk 6 ⟨3185, 3201, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_302 :
    ltS20_boxOk 6 ⟨3201, 3217, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_303 :
    ltS20_boxOk 6 ⟨3217, 3233, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_304 :
    ltS20_boxOk 6 ⟨3233, 3249, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_305 :
    ltS20_boxOk 6 ⟨3249, 3265, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_306 :
    ltS20_boxOk 6 ⟨3265, 3281, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_307 :
    ltS20_boxOk 6 ⟨3281, 3297, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_308 :
    ltS20_boxOk 6 ⟨3297, 3313, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_309 :
    ltS20_boxOk 6 ⟨3313, 3329, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_310 :
    ltS20_boxOk 6 ⟨3329, 3345, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_311 :
    ltS20_boxOk 6 ⟨3345, 3361, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_312 :
    ltS20_boxOk 6 ⟨3361, 3377, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_313 :
    ltS20_boxOk 6 ⟨3377, 3393, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_314 :
    ltS20_boxOk 6 ⟨3393, 3409, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_315 :
    ltS20_boxOk 6 ⟨3409, 3425, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_316 :
    ltS20_boxOk 6 ⟨3425, 3441, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_317 :
    ltS20_boxOk 6 ⟨3441, 3457, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_318 :
    ltS20_boxOk 6 ⟨3457, 3473, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_319 :
    ltS20_boxOk 6 ⟨3473, 3489, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_320 :
    ltS20_boxOk 6 ⟨3489, 3505, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_321 :
    ltS20_boxOk 6 ⟨3505, 3521, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_322 :
    ltS20_boxOk 6 ⟨3521, 3537, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_323 :
    ltS20_boxOk 6 ⟨3537, 3553, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_324 :
    ltS20_boxOk 6 ⟨3553, 3569, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_325 :
    ltS20_boxOk 6 ⟨3569, 3601, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_326 :
    ltS20_boxOk 6 ⟨3601, 3633, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_327 :
    ltS20_boxOk 6 ⟨3633, 3665, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_328 :
    ltS20_boxOk 6 ⟨3665, 3697, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_329 :
    ltS20_boxOk 6 ⟨3697, 3729, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_330 :
    ltS20_boxOk 6 ⟨3729, 3761, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_331 :
    ltS20_boxOk 6 ⟨3761, 3793, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_332 :
    ltS20_boxOk 6 ⟨3793, 3825, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_333 :
    ltS20_boxOk 6 ⟨3825, 3857, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_334 :
    ltS20_boxOk 6 ⟨3857, 3889, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_335 :
    ltS20_boxOk 6 ⟨3889, 3921, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_336 :
    ltS20_boxOk 6 ⟨3921, 3953, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_337 :
    ltS20_boxOk 6 ⟨3953, 3985, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_338 :
    ltS20_boxOk 6 ⟨3985, 4017, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_339 :
    ltS20_boxOk 6 ⟨4017, 4049, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_340 :
    ltS20_boxOk 6 ⟨4049, 4081, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_341 :
    ltS20_boxOk 6 ⟨4081, 4113, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_342 :
    ltS20_boxOk 6 ⟨4113, 4145, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_343 :
    ltS20_boxOk 6 ⟨4145, 4177, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_344 :
    ltS20_boxOk 6 ⟨4177, 4209, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_345 :
    ltS20_boxOk 6 ⟨4209, 4241, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_346 :
    ltS20_boxOk 6 ⟨4241, 4273, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_347 :
    ltS20_boxOk 6 ⟨4273, 4305, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_348 :
    ltS20_boxOk 6 ⟨4305, 4337, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_349 :
    ltS20_boxOk 6 ⟨4337, 4369, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_350 :
    ltS20_boxOk 6 ⟨4369, 4401, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_351 :
    ltS20_boxOk 6 ⟨4401, 4433, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_352 :
    ltS20_boxOk 6 ⟨4433, 4497, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_353 :
    ltS20_boxOk 6 ⟨4497, 4561, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_354 :
    ltS20_boxOk 6 ⟨4561, 4625, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_355 :
    ltS20_boxOk 6 ⟨4625, 4689, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_356 :
    ltS20_boxOk 6 ⟨4689, 4753, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_357 :
    ltS20_boxOk 6 ⟨4753, 4817, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_358 :
    ltS20_boxOk 6 ⟨4817, 4881, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_359 :
    ltS20_boxOk 6 ⟨4881, 4945, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_360 :
    ltS20_boxOk 6 ⟨4945, 5009, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_361 :
    ltS20_boxOk 6 ⟨5009, 5073, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_362 :
    ltS20_boxOk 6 ⟨5073, 5137, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_363 :
    ltS20_boxOk 6 ⟨5137, 5201, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_364 :
    ltS20_boxOk 6 ⟨5201, 5265, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_365 :
    ltS20_boxOk 6 ⟨5265, 5329, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_366 :
    ltS20_boxOk 6 ⟨5329, 5393, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_367 :
    ltS20_boxOk 6 ⟨5393, 5457, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_368 :
    ltS20_boxOk 6 ⟨5457, 5521, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_369 :
    ltS20_boxOk 6 ⟨5521, 5585, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_370 :
    ltS20_boxOk 6 ⟨5585, 5649, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_371 :
    ltS20_boxOk 6 ⟨5649, 5713, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_372 :
    ltS20_boxOk 6 ⟨5713, 5777, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_373 :
    ltS20_boxOk 6 ⟨5777, 5841, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_374 :
    ltS20_boxOk 6 ⟨5841, 5905, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_375 :
    ltS20_boxOk 6 ⟨5905, 6033, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_376 :
    ltS20_boxOk 6 ⟨6033, 6161, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_377 :
    ltS20_boxOk 6 ⟨6161, 6289, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_378 :
    ltS20_boxOk 6 ⟨6289, 6417, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_379 :
    ltS20_boxOk 6 ⟨6417, 6545, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_380 :
    ltS20_boxOk 6 ⟨6545, 6673, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_381 :
    ltS20_boxOk 6 ⟨6673, 6801, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_382 :
    ltS20_boxOk 6 ⟨6801, 6929, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_383 :
    ltS20_boxOk 6 ⟨6929, 7057, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_384 :
    ltS20_boxOk 6 ⟨7057, 7185, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_385 :
    ltS20_boxOk 6 ⟨7185, 7313, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_386 :
    ltS20_boxOk 6 ⟨7313, 7441, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_387 :
    ltS20_boxOk 6 ⟨7441, 7569, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_388 :
    ltS20_boxOk 6 ⟨7569, 7697, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_389 :
    ltS20_boxOk 6 ⟨7697, 7825, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_390 :
    ltS20_boxOk 6 ⟨7825, 7953, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_391 :
    ltS20_boxOk 6 ⟨7953, 8081, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_392 :
    ltS20_boxOk 6 ⟨8081, 8209, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_393 :
    ltS20_boxOk 6 ⟨8209, 8337, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_394 :
    ltS20_boxOk 6 ⟨8337, 8465, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_395 :
    ltS20_boxOk 6 ⟨8465, 8593, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_396 :
    ltS20_boxOk 6 ⟨8593, 8849, 256, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_397 :
    ltS20_boxOk 6 ⟨8849, 9105, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_398 :
    ltS20_boxOk 6 ⟨9105, 9361, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_399 :
    ltS20_boxOk 6 ⟨9361, 9617, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_400 :
    ltS20_boxOk 6 ⟨9617, 9873, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_401 :
    ltS20_boxOk 6 ⟨9873, 10129, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_402 :
    ltS20_boxOk 6 ⟨10129, 10385, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_403 :
    ltS20_boxOk 6 ⟨10385, 10641, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_404 :
    ltS20_boxOk 6 ⟨10641, 10897, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_405 :
    ltS20_boxOk 6 ⟨10897, 11153, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_406 :
    ltS20_boxOk 6 ⟨11153, 11409, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_407 :
    ltS20_boxOk 6 ⟨11409, 11665, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_408 :
    ltS20_boxOk 6 ⟨11665, 11921, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_409 :
    ltS20_boxOk 6 ⟨11921, 12177, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_410 :
    ltS20_boxOk 6 ⟨12177, 12433, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_411 :
    ltS20_boxOk 6 ⟨12433, 12689, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_412 :
    ltS20_boxOk 6 ⟨12689, 12945, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_413 :
    ltS20_boxOk 6 ⟨12945, 13201, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_414 :
    ltS20_boxOk 6 ⟨13201, 13457, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_415 :
    ltS20_boxOk 6 ⟨13457, 13713, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_416 :
    ltS20_boxOk 6 ⟨13713, 13969, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_417 :
    ltS20_boxOk 6 ⟨13969, 14336, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      1967 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      7 1 (ltS20_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_59 <|
  hr
private theorem ltS20_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      2335 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      1967 256 (ltS20_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_119 <|
  hr
private theorem ltS20_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      2499 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      2335 256 (ltS20_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_179 <|
  hr
private theorem ltS20_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      2665 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      2499 256 (ltS20_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_239 <|
  hr
private theorem ltS20_sp6_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      3169 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      2665 256 (ltS20_sp6_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_299 <|
  hr
private theorem ltS20_sp6_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      4945 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      3169 256 (ltS20_sp6_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_359 <|
  hr
private theorem ltS20_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      4945 256 ltS20_sp6_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp6_417 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      6 56 1
      7 1 ltS20_sp6_boxes = true :=
  ltS20_sp6_ok_s0 <|
  ltS20_sp6_ok_s1 <|
  ltS20_sp6_ok_s2 <|
  ltS20_sp6_ok_s3 <|
  ltS20_sp6_ok_s4 <|
  ltS20_sp6_ok_s5 <|
  ltS20_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
