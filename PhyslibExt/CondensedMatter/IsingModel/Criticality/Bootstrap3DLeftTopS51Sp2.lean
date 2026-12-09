/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS51Core

/-!
# Single Spin Chunk 2 for `[0.5125, 0.5130] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS51` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS51_sp6_0 :
    ltS51_boxOk 6 ⟨896, 897, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_1 :
    ltS51_boxOk 6 ⟨897, 898, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_2 :
    ltS51_boxOk 6 ⟨1796, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_3 :
    ltS51_boxOk 6 ⟨1797, 1798, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_4 :
    ltS51_boxOk 6 ⟨1798, 1799, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_5 :
    ltS51_boxOk 6 ⟨1799, 1800, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_6 :
    ltS51_boxOk 6 ⟨1800, 1801, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_7 :
    ltS51_boxOk 6 ⟨1801, 1802, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_8 :
    ltS51_boxOk 6 ⟨1802, 1803, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_9 :
    ltS51_boxOk 6 ⟨1803, 1805, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_10 :
    ltS51_boxOk 6 ⟨1805, 1807, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_11 :
    ltS51_boxOk 6 ⟨1807, 1809, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_12 :
    ltS51_boxOk 6 ⟨1809, 1811, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_13 :
    ltS51_boxOk 6 ⟨1811, 1813, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_14 :
    ltS51_boxOk 6 ⟨1813, 1815, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_15 :
    ltS51_boxOk 6 ⟨1815, 1817, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_16 :
    ltS51_boxOk 6 ⟨1817, 1819, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_17 :
    ltS51_boxOk 6 ⟨1819, 1821, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_18 :
    ltS51_boxOk 6 ⟨1821, 1823, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_19 :
    ltS51_boxOk 6 ⟨1823, 1827, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_20 :
    ltS51_boxOk 6 ⟨1827, 1831, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_21 :
    ltS51_boxOk 6 ⟨1831, 1835, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_22 :
    ltS51_boxOk 6 ⟨1835, 1839, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_23 :
    ltS51_boxOk 6 ⟨1839, 1843, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_24 :
    ltS51_boxOk 6 ⟨1843, 1847, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_25 :
    ltS51_boxOk 6 ⟨1847, 1851, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_26 :
    ltS51_boxOk 6 ⟨1851, 1855, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_27 :
    ltS51_boxOk 6 ⟨1855, 1859, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_28 :
    ltS51_boxOk 6 ⟨1859, 1863, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_29 :
    ltS51_boxOk 6 ⟨1863, 1867, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_30 :
    ltS51_boxOk 6 ⟨1867, 1871, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_31 :
    ltS51_boxOk 6 ⟨1871, 1875, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_32 :
    ltS51_boxOk 6 ⟨1875, 1883, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_33 :
    ltS51_boxOk 6 ⟨1883, 1891, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_34 :
    ltS51_boxOk 6 ⟨1891, 1899, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_35 :
    ltS51_boxOk 6 ⟨1899, 1907, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_36 :
    ltS51_boxOk 6 ⟨1907, 1915, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_37 :
    ltS51_boxOk 6 ⟨1915, 1923, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_38 :
    ltS51_boxOk 6 ⟨1923, 1931, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_39 :
    ltS51_boxOk 6 ⟨1931, 1939, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_40 :
    ltS51_boxOk 6 ⟨1939, 1947, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_41 :
    ltS51_boxOk 6 ⟨1947, 1955, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_42 :
    ltS51_boxOk 6 ⟨1955, 1963, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_43 :
    ltS51_boxOk 6 ⟨1963, 1971, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_44 :
    ltS51_boxOk 6 ⟨1971, 1979, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_45 :
    ltS51_boxOk 6 ⟨1979, 1987, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_46 :
    ltS51_boxOk 6 ⟨1987, 1995, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_47 :
    ltS51_boxOk 6 ⟨1995, 2003, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_48 :
    ltS51_boxOk 6 ⟨2003, 2011, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_49 :
    ltS51_boxOk 6 ⟨2011, 2019, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_50 :
    ltS51_boxOk 6 ⟨2019, 2027, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_51 :
    ltS51_boxOk 6 ⟨2027, 2035, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_52 :
    ltS51_boxOk 6 ⟨2035, 2043, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_53 :
    ltS51_boxOk 6 ⟨2043, 2051, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_54 :
    ltS51_boxOk 6 ⟨2051, 2059, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_55 :
    ltS51_boxOk 6 ⟨2059, 2067, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_56 :
    ltS51_boxOk 6 ⟨2067, 2075, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_57 :
    ltS51_boxOk 6 ⟨2075, 2083, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_58 :
    ltS51_boxOk 6 ⟨2083, 2091, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_59 :
    ltS51_boxOk 6 ⟨2091, 2099, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_60 :
    ltS51_boxOk 6 ⟨2099, 2107, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_61 :
    ltS51_boxOk 6 ⟨2107, 2115, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_62 :
    ltS51_boxOk 6 ⟨2115, 2123, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_63 :
    ltS51_boxOk 6 ⟨2123, 2131, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_64 :
    ltS51_boxOk 6 ⟨2131, 2139, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_65 :
    ltS51_boxOk 6 ⟨2139, 2147, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_66 :
    ltS51_boxOk 6 ⟨2147, 2155, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_67 :
    ltS51_boxOk 6 ⟨2155, 2163, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_68 :
    ltS51_boxOk 6 ⟨2163, 2171, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_69 :
    ltS51_boxOk 6 ⟨2171, 2179, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_70 :
    ltS51_boxOk 6 ⟨2179, 2187, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_71 :
    ltS51_boxOk 6 ⟨2187, 2195, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_72 :
    ltS51_boxOk 6 ⟨2195, 2203, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_73 :
    ltS51_boxOk 6 ⟨2203, 2211, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_74 :
    ltS51_boxOk 6 ⟨2211, 2219, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_75 :
    ltS51_boxOk 6 ⟨2219, 2227, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_76 :
    ltS51_boxOk 6 ⟨2227, 2235, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_77 :
    ltS51_boxOk 6 ⟨2235, 2243, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_78 :
    ltS51_boxOk 6 ⟨2243, 2251, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_79 :
    ltS51_boxOk 6 ⟨2251, 2259, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_80 :
    ltS51_boxOk 6 ⟨2259, 2267, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_81 :
    ltS51_boxOk 6 ⟨2267, 2275, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_82 :
    ltS51_boxOk 6 ⟨2275, 2283, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_83 :
    ltS51_boxOk 6 ⟨2283, 2291, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_84 :
    ltS51_boxOk 6 ⟨2291, 2299, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_85 :
    ltS51_boxOk 6 ⟨2299, 2307, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_86 :
    ltS51_boxOk 6 ⟨2307, 2315, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_87 :
    ltS51_boxOk 6 ⟨2315, 2323, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_88 :
    ltS51_boxOk 6 ⟨2323, 2331, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_89 :
    ltS51_boxOk 6 ⟨2331, 2339, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_90 :
    ltS51_boxOk 6 ⟨2339, 2347, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_91 :
    ltS51_boxOk 6 ⟨2347, 2355, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_92 :
    ltS51_boxOk 6 ⟨2355, 2363, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_93 :
    ltS51_boxOk 6 ⟨2363, 2371, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_94 :
    ltS51_boxOk 6 ⟨2371, 2379, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_95 :
    ltS51_boxOk 6 ⟨2379, 2387, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_96 :
    ltS51_boxOk 6 ⟨2387, 2395, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_97 :
    ltS51_boxOk 6 ⟨2395, 2403, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_98 :
    ltS51_boxOk 6 ⟨2403, 2411, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_99 :
    ltS51_boxOk 6 ⟨2411, 2419, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_100 :
    ltS51_boxOk 6 ⟨2419, 2427, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_101 :
    ltS51_boxOk 6 ⟨2427, 2435, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_102 :
    ltS51_boxOk 6 ⟨2435, 2439, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_103 :
    ltS51_boxOk 6 ⟨2439, 2443, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_104 :
    ltS51_boxOk 6 ⟨2443, 2447, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_105 :
    ltS51_boxOk 6 ⟨2447, 2451, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_106 :
    ltS51_boxOk 6 ⟨2451, 2455, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_107 :
    ltS51_boxOk 6 ⟨2455, 2459, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_108 :
    ltS51_boxOk 6 ⟨2459, 2463, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_109 :
    ltS51_boxOk 6 ⟨2463, 2467, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_110 :
    ltS51_boxOk 6 ⟨2467, 2471, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_111 :
    ltS51_boxOk 6 ⟨2471, 2475, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_112 :
    ltS51_boxOk 6 ⟨2475, 2479, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_113 :
    ltS51_boxOk 6 ⟨2479, 2483, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_114 :
    ltS51_boxOk 6 ⟨2483, 2487, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_115 :
    ltS51_boxOk 6 ⟨2487, 2491, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_116 :
    ltS51_boxOk 6 ⟨2491, 2495, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_117 :
    ltS51_boxOk 6 ⟨2495, 2499, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_118 :
    ltS51_boxOk 6 ⟨2499, 2503, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_119 :
    ltS51_boxOk 6 ⟨2503, 2507, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_120 :
    ltS51_boxOk 6 ⟨2507, 2511, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_121 :
    ltS51_boxOk 6 ⟨2511, 2515, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_122 :
    ltS51_boxOk 6 ⟨2515, 2519, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_123 :
    ltS51_boxOk 6 ⟨2519, 2523, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_124 :
    ltS51_boxOk 6 ⟨2523, 2527, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_125 :
    ltS51_boxOk 6 ⟨2527, 2531, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_126 :
    ltS51_boxOk 6 ⟨2531, 2535, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_127 :
    ltS51_boxOk 6 ⟨2535, 2539, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_128 :
    ltS51_boxOk 6 ⟨2539, 2543, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_129 :
    ltS51_boxOk 6 ⟨2543, 2551, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_130 :
    ltS51_boxOk 6 ⟨2551, 2559, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_131 :
    ltS51_boxOk 6 ⟨2559, 2567, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_132 :
    ltS51_boxOk 6 ⟨2567, 2575, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_133 :
    ltS51_boxOk 6 ⟨2575, 2583, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_134 :
    ltS51_boxOk 6 ⟨2583, 2591, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_135 :
    ltS51_boxOk 6 ⟨2591, 2599, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_136 :
    ltS51_boxOk 6 ⟨2599, 2607, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_137 :
    ltS51_boxOk 6 ⟨2607, 2615, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_138 :
    ltS51_boxOk 6 ⟨2615, 2623, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_139 :
    ltS51_boxOk 6 ⟨2623, 2631, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_140 :
    ltS51_boxOk 6 ⟨2631, 2639, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_141 :
    ltS51_boxOk 6 ⟨2639, 2647, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_142 :
    ltS51_boxOk 6 ⟨2647, 2655, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_143 :
    ltS51_boxOk 6 ⟨2655, 2663, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_144 :
    ltS51_boxOk 6 ⟨2663, 2679, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_145 :
    ltS51_boxOk 6 ⟨2679, 2695, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_146 :
    ltS51_boxOk 6 ⟨2695, 2711, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_147 :
    ltS51_boxOk 6 ⟨2711, 2727, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_148 :
    ltS51_boxOk 6 ⟨2727, 2743, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_149 :
    ltS51_boxOk 6 ⟨2743, 2759, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_150 :
    ltS51_boxOk 6 ⟨2759, 2775, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_151 :
    ltS51_boxOk 6 ⟨2775, 2791, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_152 :
    ltS51_boxOk 6 ⟨2791, 2807, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_153 :
    ltS51_boxOk 6 ⟨2807, 2823, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_154 :
    ltS51_boxOk 6 ⟨2823, 2839, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_155 :
    ltS51_boxOk 6 ⟨2839, 2855, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_156 :
    ltS51_boxOk 6 ⟨2855, 2871, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_157 :
    ltS51_boxOk 6 ⟨2871, 2887, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_158 :
    ltS51_boxOk 6 ⟨2887, 2919, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_159 :
    ltS51_boxOk 6 ⟨2919, 2951, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_160 :
    ltS51_boxOk 6 ⟨2951, 2983, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_161 :
    ltS51_boxOk 6 ⟨2983, 3015, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_162 :
    ltS51_boxOk 6 ⟨3015, 3047, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_163 :
    ltS51_boxOk 6 ⟨3047, 3079, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_164 :
    ltS51_boxOk 6 ⟨3079, 3111, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_165 :
    ltS51_boxOk 6 ⟨3111, 3143, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_166 :
    ltS51_boxOk 6 ⟨3143, 3175, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_167 :
    ltS51_boxOk 6 ⟨3175, 3207, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_168 :
    ltS51_boxOk 6 ⟨3207, 3239, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_169 :
    ltS51_boxOk 6 ⟨3239, 3271, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_170 :
    ltS51_boxOk 6 ⟨3271, 3303, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_171 :
    ltS51_boxOk 6 ⟨3303, 3335, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_172 :
    ltS51_boxOk 6 ⟨3335, 3399, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_173 :
    ltS51_boxOk 6 ⟨3399, 3463, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_174 :
    ltS51_boxOk 6 ⟨3463, 3527, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_175 :
    ltS51_boxOk 6 ⟨3527, 3591, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_176 :
    ltS51_boxOk 6 ⟨3591, 3655, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_177 :
    ltS51_boxOk 6 ⟨3655, 3719, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_178 :
    ltS51_boxOk 6 ⟨3719, 3783, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_179 :
    ltS51_boxOk 6 ⟨3783, 3847, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_180 :
    ltS51_boxOk 6 ⟨3847, 3911, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_181 :
    ltS51_boxOk 6 ⟨3911, 3975, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_182 :
    ltS51_boxOk 6 ⟨3975, 4039, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_183 :
    ltS51_boxOk 6 ⟨4039, 4103, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_184 :
    ltS51_boxOk 6 ⟨4103, 4167, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_185 :
    ltS51_boxOk 6 ⟨4167, 4295, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_186 :
    ltS51_boxOk 6 ⟨4295, 4423, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_187 :
    ltS51_boxOk 6 ⟨4423, 4551, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_188 :
    ltS51_boxOk 6 ⟨4551, 4679, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_189 :
    ltS51_boxOk 6 ⟨4679, 4807, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_190 :
    ltS51_boxOk 6 ⟨4807, 4935, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_191 :
    ltS51_boxOk 6 ⟨4935, 5063, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_192 :
    ltS51_boxOk 6 ⟨5063, 5191, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_193 :
    ltS51_boxOk 6 ⟨5191, 5319, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_194 :
    ltS51_boxOk 6 ⟨5319, 5447, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_195 :
    ltS51_boxOk 6 ⟨5447, 5575, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_196 :
    ltS51_boxOk 6 ⟨5575, 5703, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_197 :
    ltS51_boxOk 6 ⟨5703, 5959, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_198 :
    ltS51_boxOk 6 ⟨5959, 6215, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_199 :
    ltS51_boxOk 6 ⟨6215, 6471, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_200 :
    ltS51_boxOk 6 ⟨6471, 6727, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_201 :
    ltS51_boxOk 6 ⟨6727, 6983, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_202 :
    ltS51_boxOk 6 ⟨6983, 7239, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_203 :
    ltS51_boxOk 6 ⟨7239, 7495, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_204 :
    ltS51_boxOk 6 ⟨7495, 7751, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_205 :
    ltS51_boxOk 6 ⟨7751, 8007, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_206 :
    ltS51_boxOk 6 ⟨8007, 8263, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_207 :
    ltS51_boxOk 6 ⟨8263, 8519, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_208 :
    ltS51_boxOk 6 ⟨8519, 8775, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_209 :
    ltS51_boxOk 6 ⟨8775, 9287, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_210 :
    ltS51_boxOk 6 ⟨9287, 9799, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_211 :
    ltS51_boxOk 6 ⟨9799, 10311, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_212 :
    ltS51_boxOk 6 ⟨10311, 10823, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_213 :
    ltS51_boxOk 6 ⟨10823, 11335, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_214 :
    ltS51_boxOk 6 ⟨11335, 11847, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_215 :
    ltS51_boxOk 6 ⟨11847, 12359, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_216 :
    ltS51_boxOk 6 ⟨12359, 12871, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_217 :
    ltS51_boxOk 6 ⟨12871, 13383, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_218 :
    ltS51_boxOk 6 ⟨13383, 13895, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_219 :
    ltS51_boxOk 6 ⟨13895, 14407, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_220 :
    ltS51_boxOk 6 ⟨14407, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      6 60 1
      2099 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      6 60 1
      7 1 (ltS51_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_59 <|
  hr
private theorem ltS51_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      6 60 1
      2507 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      6 60 1
      2099 256 (ltS51_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_119 <|
  hr
private theorem ltS51_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      6 60 1
      3847 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      6 60 1
      2507 256 (ltS51_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_179 <|
  hr
private theorem ltS51_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      6 60 1
      3847 256 ltS51_sp6_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp6_220 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS51_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      6 60 1
      7 1 ltS51_sp6_boxes = true :=
  ltS51_sp6_ok_s0 <|
  ltS51_sp6_ok_s1 <|
  ltS51_sp6_ok_s2 <|
  ltS51_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
