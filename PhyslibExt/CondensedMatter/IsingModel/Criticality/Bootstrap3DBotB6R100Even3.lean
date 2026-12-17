/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R100Core

/-!
# Mixed Even Chunk 3 for `[0.517,0.5177]x[1.3965,1.397]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_00_ev6_0 :
    b6r1_00_evBoxOk 6 ⟨1792, 1793, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_1 :
    b6r1_00_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_2 :
    b6r1_00_evBoxOk 6 ⟨1794, 1795, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_3 :
    b6r1_00_evBoxOk 6 ⟨1795, 1796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_4 :
    b6r1_00_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_5 :
    b6r1_00_evBoxOk 6 ⟨1797, 1798, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_6 :
    b6r1_00_evBoxOk 6 ⟨1798, 1799, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_7 :
    b6r1_00_evBoxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_8 :
    b6r1_00_evBoxOk 6 ⟨1800, 1801, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_9 :
    b6r1_00_evBoxOk 6 ⟨1801, 1803, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_10 :
    b6r1_00_evBoxOk 6 ⟨1803, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_11 :
    b6r1_00_evBoxOk 6 ⟨1805, 1807, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_12 :
    b6r1_00_evBoxOk 6 ⟨1807, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_13 :
    b6r1_00_evBoxOk 6 ⟨1809, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_14 :
    b6r1_00_evBoxOk 6 ⟨1811, 1815, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_15 :
    b6r1_00_evBoxOk 6 ⟨1815, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_16 :
    b6r1_00_evBoxOk 6 ⟨1819, 1823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_17 :
    b6r1_00_evBoxOk 6 ⟨1823, 1827, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_18 :
    b6r1_00_evBoxOk 6 ⟨1827, 1831, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_19 :
    b6r1_00_evBoxOk 6 ⟨1831, 1835, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_20 :
    b6r1_00_evBoxOk 6 ⟨1835, 1839, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_21 :
    b6r1_00_evBoxOk 6 ⟨1839, 1843, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_22 :
    b6r1_00_evBoxOk 6 ⟨1843, 1851, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_23 :
    b6r1_00_evBoxOk 6 ⟨1851, 1859, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_24 :
    b6r1_00_evBoxOk 6 ⟨1859, 1867, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_25 :
    b6r1_00_evBoxOk 6 ⟨1867, 1875, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_26 :
    b6r1_00_evBoxOk 6 ⟨1875, 1883, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_27 :
    b6r1_00_evBoxOk 6 ⟨1883, 1891, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_28 :
    b6r1_00_evBoxOk 6 ⟨1891, 1899, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_29 :
    b6r1_00_evBoxOk 6 ⟨1899, 1907, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_30 :
    b6r1_00_evBoxOk 6 ⟨1907, 1915, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_31 :
    b6r1_00_evBoxOk 6 ⟨1915, 1923, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_32 :
    b6r1_00_evBoxOk 6 ⟨1923, 1931, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_33 :
    b6r1_00_evBoxOk 6 ⟨1931, 1939, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_34 :
    b6r1_00_evBoxOk 6 ⟨1939, 1947, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_35 :
    b6r1_00_evBoxOk 6 ⟨1947, 1955, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_36 :
    b6r1_00_evBoxOk 6 ⟨1955, 1963, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_37 :
    b6r1_00_evBoxOk 6 ⟨1963, 1971, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_38 :
    b6r1_00_evBoxOk 6 ⟨1971, 1979, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_39 :
    b6r1_00_evBoxOk 6 ⟨1979, 1987, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_40 :
    b6r1_00_evBoxOk 6 ⟨1987, 1995, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_41 :
    b6r1_00_evBoxOk 6 ⟨1995, 2003, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_42 :
    b6r1_00_evBoxOk 6 ⟨2003, 2011, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_43 :
    b6r1_00_evBoxOk 6 ⟨2011, 2019, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_44 :
    b6r1_00_evBoxOk 6 ⟨2019, 2027, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_45 :
    b6r1_00_evBoxOk 6 ⟨2027, 2035, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_46 :
    b6r1_00_evBoxOk 6 ⟨2035, 2043, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_47 :
    b6r1_00_evBoxOk 6 ⟨2043, 2051, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_48 :
    b6r1_00_evBoxOk 6 ⟨2051, 2059, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_49 :
    b6r1_00_evBoxOk 6 ⟨2059, 2067, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_50 :
    b6r1_00_evBoxOk 6 ⟨2067, 2075, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_51 :
    b6r1_00_evBoxOk 6 ⟨2075, 2083, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_52 :
    b6r1_00_evBoxOk 6 ⟨2083, 2087, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_53 :
    b6r1_00_evBoxOk 6 ⟨2087, 2091, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_54 :
    b6r1_00_evBoxOk 6 ⟨2091, 2095, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_55 :
    b6r1_00_evBoxOk 6 ⟨2095, 2099, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_56 :
    b6r1_00_evBoxOk 6 ⟨2099, 2103, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_57 :
    b6r1_00_evBoxOk 6 ⟨2103, 2107, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_58 :
    b6r1_00_evBoxOk 6 ⟨2107, 2111, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_59 :
    b6r1_00_evBoxOk 6 ⟨2111, 2115, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_60 :
    b6r1_00_evBoxOk 6 ⟨2115, 2119, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_61 :
    b6r1_00_evBoxOk 6 ⟨2119, 2123, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_62 :
    b6r1_00_evBoxOk 6 ⟨2123, 2127, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_63 :
    b6r1_00_evBoxOk 6 ⟨2127, 2131, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_64 :
    b6r1_00_evBoxOk 6 ⟨2131, 2135, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_65 :
    b6r1_00_evBoxOk 6 ⟨2135, 2139, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_66 :
    b6r1_00_evBoxOk 6 ⟨2139, 2143, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_67 :
    b6r1_00_evBoxOk 6 ⟨2143, 2147, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_68 :
    b6r1_00_evBoxOk 6 ⟨2147, 2151, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_69 :
    b6r1_00_evBoxOk 6 ⟨2151, 2155, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_70 :
    b6r1_00_evBoxOk 6 ⟨2155, 2159, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_71 :
    b6r1_00_evBoxOk 6 ⟨2159, 2163, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_72 :
    b6r1_00_evBoxOk 6 ⟨2163, 2167, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_73 :
    b6r1_00_evBoxOk 6 ⟨2167, 2171, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_74 :
    b6r1_00_evBoxOk 6 ⟨2171, 2175, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_75 :
    b6r1_00_evBoxOk 6 ⟨2175, 2179, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_76 :
    b6r1_00_evBoxOk 6 ⟨2179, 2183, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_77 :
    b6r1_00_evBoxOk 6 ⟨2183, 2187, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_78 :
    b6r1_00_evBoxOk 6 ⟨2187, 2191, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_79 :
    b6r1_00_evBoxOk 6 ⟨2191, 2195, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_80 :
    b6r1_00_evBoxOk 6 ⟨2195, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_81 :
    b6r1_00_evBoxOk 6 ⟨2199, 2203, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_82 :
    b6r1_00_evBoxOk 6 ⟨2203, 2207, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_83 :
    b6r1_00_evBoxOk 6 ⟨2207, 2211, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_84 :
    b6r1_00_evBoxOk 6 ⟨2211, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_85 :
    b6r1_00_evBoxOk 6 ⟨2215, 2219, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_86 :
    b6r1_00_evBoxOk 6 ⟨2219, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_87 :
    b6r1_00_evBoxOk 6 ⟨2223, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_88 :
    b6r1_00_evBoxOk 6 ⟨2227, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_89 :
    b6r1_00_evBoxOk 6 ⟨2231, 2235, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_90 :
    b6r1_00_evBoxOk 6 ⟨2235, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_91 :
    b6r1_00_evBoxOk 6 ⟨2239, 2247, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_92 :
    b6r1_00_evBoxOk 6 ⟨2247, 2255, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_93 :
    b6r1_00_evBoxOk 6 ⟨2255, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_94 :
    b6r1_00_evBoxOk 6 ⟨2263, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_95 :
    b6r1_00_evBoxOk 6 ⟨2271, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_96 :
    b6r1_00_evBoxOk 6 ⟨2279, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_97 :
    b6r1_00_evBoxOk 6 ⟨2287, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_98 :
    b6r1_00_evBoxOk 6 ⟨2295, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_99 :
    b6r1_00_evBoxOk 6 ⟨2303, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_100 :
    b6r1_00_evBoxOk 6 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_101 :
    b6r1_00_evBoxOk 6 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_102 :
    b6r1_00_evBoxOk 6 ⟨2327, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_103 :
    b6r1_00_evBoxOk 6 ⟨2335, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_104 :
    b6r1_00_evBoxOk 6 ⟨2343, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_105 :
    b6r1_00_evBoxOk 6 ⟨2351, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_106 :
    b6r1_00_evBoxOk 6 ⟨2359, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_107 :
    b6r1_00_evBoxOk 6 ⟨2367, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_108 :
    b6r1_00_evBoxOk 6 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_109 :
    b6r1_00_evBoxOk 6 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_110 :
    b6r1_00_evBoxOk 6 ⟨2391, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_111 :
    b6r1_00_evBoxOk 6 ⟨2399, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_112 :
    b6r1_00_evBoxOk 6 ⟨2407, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_113 :
    b6r1_00_evBoxOk 6 ⟨2415, 2423, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_114 :
    b6r1_00_evBoxOk 6 ⟨2423, 2431, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_115 :
    b6r1_00_evBoxOk 6 ⟨2431, 2439, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_116 :
    b6r1_00_evBoxOk 6 ⟨2439, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_117 :
    b6r1_00_evBoxOk 6 ⟨2447, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_118 :
    b6r1_00_evBoxOk 6 ⟨2455, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_119 :
    b6r1_00_evBoxOk 6 ⟨2463, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_120 :
    b6r1_00_evBoxOk 6 ⟨2471, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_121 :
    b6r1_00_evBoxOk 6 ⟨2479, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_122 :
    b6r1_00_evBoxOk 6 ⟨2487, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_123 :
    b6r1_00_evBoxOk 6 ⟨2495, 2503, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_124 :
    b6r1_00_evBoxOk 6 ⟨2503, 2511, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_125 :
    b6r1_00_evBoxOk 6 ⟨2511, 2519, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_126 :
    b6r1_00_evBoxOk 6 ⟨2519, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_127 :
    b6r1_00_evBoxOk 6 ⟨2527, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_128 :
    b6r1_00_evBoxOk 6 ⟨2535, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_129 :
    b6r1_00_evBoxOk 6 ⟨2543, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_130 :
    b6r1_00_evBoxOk 6 ⟨2551, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_131 :
    b6r1_00_evBoxOk 6 ⟨2559, 2567, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_132 :
    b6r1_00_evBoxOk 6 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_133 :
    b6r1_00_evBoxOk 6 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_134 :
    b6r1_00_evBoxOk 6 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_135 :
    b6r1_00_evBoxOk 6 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_136 :
    b6r1_00_evBoxOk 6 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_137 :
    b6r1_00_evBoxOk 6 ⟨2587, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_138 :
    b6r1_00_evBoxOk 6 ⟨2591, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_139 :
    b6r1_00_evBoxOk 6 ⟨2595, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_140 :
    b6r1_00_evBoxOk 6 ⟨2599, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_141 :
    b6r1_00_evBoxOk 6 ⟨2603, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_142 :
    b6r1_00_evBoxOk 6 ⟨2607, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_143 :
    b6r1_00_evBoxOk 6 ⟨2611, 2615, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_144 :
    b6r1_00_evBoxOk 6 ⟨2615, 2619, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_145 :
    b6r1_00_evBoxOk 6 ⟨2619, 2623, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_146 :
    b6r1_00_evBoxOk 6 ⟨2623, 2627, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_147 :
    b6r1_00_evBoxOk 6 ⟨2627, 2631, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_148 :
    b6r1_00_evBoxOk 6 ⟨2631, 2633, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_149 :
    b6r1_00_evBoxOk 6 ⟨2633, 2635, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_150 :
    b6r1_00_evBoxOk 6 ⟨2635, 2637, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_151 :
    b6r1_00_evBoxOk 6 ⟨2637, 2639, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_152 :
    b6r1_00_evBoxOk 6 ⟨2639, 2641, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_153 :
    b6r1_00_evBoxOk 6 ⟨2641, 2643, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_154 :
    b6r1_00_evBoxOk 6 ⟨2643, 2645, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_155 :
    b6r1_00_evBoxOk 6 ⟨2645, 2647, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_156 :
    b6r1_00_evBoxOk 6 ⟨2647, 2649, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_157 :
    b6r1_00_evBoxOk 6 ⟨2649, 2651, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_158 :
    b6r1_00_evBoxOk 6 ⟨2651, 2653, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_159 :
    b6r1_00_evBoxOk 6 ⟨2653, 2655, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_160 :
    b6r1_00_evBoxOk 6 ⟨2655, 2657, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_161 :
    b6r1_00_evBoxOk 6 ⟨2657, 2659, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_162 :
    b6r1_00_evBoxOk 6 ⟨2659, 2661, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_163 :
    b6r1_00_evBoxOk 6 ⟨2661, 2663, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_164 :
    b6r1_00_evBoxOk 6 ⟨2663, 2665, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_165 :
    b6r1_00_evBoxOk 6 ⟨2665, 2667, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_166 :
    b6r1_00_evBoxOk 6 ⟨2667, 2669, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_167 :
    b6r1_00_evBoxOk 6 ⟨2669, 2671, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_168 :
    b6r1_00_evBoxOk 6 ⟨2671, 2675, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_169 :
    b6r1_00_evBoxOk 6 ⟨2675, 2679, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_170 :
    b6r1_00_evBoxOk 6 ⟨2679, 2683, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_171 :
    b6r1_00_evBoxOk 6 ⟨2683, 2687, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_172 :
    b6r1_00_evBoxOk 6 ⟨2687, 2691, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_173 :
    b6r1_00_evBoxOk 6 ⟨2691, 2695, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_174 :
    b6r1_00_evBoxOk 6 ⟨2695, 2699, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_175 :
    b6r1_00_evBoxOk 6 ⟨2699, 2703, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_176 :
    b6r1_00_evBoxOk 6 ⟨2703, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_177 :
    b6r1_00_evBoxOk 6 ⟨2707, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_178 :
    b6r1_00_evBoxOk 6 ⟨2711, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_179 :
    b6r1_00_evBoxOk 6 ⟨2715, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_180 :
    b6r1_00_evBoxOk 6 ⟨2719, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_181 :
    b6r1_00_evBoxOk 6 ⟨2723, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_182 :
    b6r1_00_evBoxOk 6 ⟨2727, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_183 :
    b6r1_00_evBoxOk 6 ⟨2731, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_184 :
    b6r1_00_evBoxOk 6 ⟨2735, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_185 :
    b6r1_00_evBoxOk 6 ⟨2739, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_186 :
    b6r1_00_evBoxOk 6 ⟨2743, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_187 :
    b6r1_00_evBoxOk 6 ⟨2747, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_188 :
    b6r1_00_evBoxOk 6 ⟨2751, 2759, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_189 :
    b6r1_00_evBoxOk 6 ⟨2759, 2767, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_190 :
    b6r1_00_evBoxOk 6 ⟨2767, 2775, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_191 :
    b6r1_00_evBoxOk 6 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_192 :
    b6r1_00_evBoxOk 6 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_193 :
    b6r1_00_evBoxOk 6 ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_194 :
    b6r1_00_evBoxOk 6 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_195 :
    b6r1_00_evBoxOk 6 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_196 :
    b6r1_00_evBoxOk 6 ⟨2815, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_197 :
    b6r1_00_evBoxOk 6 ⟨2823, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_198 :
    b6r1_00_evBoxOk 6 ⟨2831, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_199 :
    b6r1_00_evBoxOk 6 ⟨2839, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_200 :
    b6r1_00_evBoxOk 6 ⟨2847, 2855, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_201 :
    b6r1_00_evBoxOk 6 ⟨2855, 2863, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_202 :
    b6r1_00_evBoxOk 6 ⟨2863, 2871, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_203 :
    b6r1_00_evBoxOk 6 ⟨2871, 2879, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_204 :
    b6r1_00_evBoxOk 6 ⟨2879, 2887, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_205 :
    b6r1_00_evBoxOk 6 ⟨2887, 2895, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_206 :
    b6r1_00_evBoxOk 6 ⟨2895, 2903, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_207 :
    b6r1_00_evBoxOk 6 ⟨2903, 2911, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_208 :
    b6r1_00_evBoxOk 6 ⟨2911, 2919, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_209 :
    b6r1_00_evBoxOk 6 ⟨2919, 2927, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_210 :
    b6r1_00_evBoxOk 6 ⟨2927, 2935, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_211 :
    b6r1_00_evBoxOk 6 ⟨2935, 2943, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_212 :
    b6r1_00_evBoxOk 6 ⟨2943, 2951, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_213 :
    b6r1_00_evBoxOk 6 ⟨2951, 2959, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_214 :
    b6r1_00_evBoxOk 6 ⟨2959, 2967, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_215 :
    b6r1_00_evBoxOk 6 ⟨2967, 2975, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_216 :
    b6r1_00_evBoxOk 6 ⟨2975, 2983, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_217 :
    b6r1_00_evBoxOk 6 ⟨2983, 2991, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_218 :
    b6r1_00_evBoxOk 6 ⟨2991, 2999, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_219 :
    b6r1_00_evBoxOk 6 ⟨2999, 3007, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_220 :
    b6r1_00_evBoxOk 6 ⟨3007, 3015, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_221 :
    b6r1_00_evBoxOk 6 ⟨3015, 3023, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_222 :
    b6r1_00_evBoxOk 6 ⟨3023, 3031, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_223 :
    b6r1_00_evBoxOk 6 ⟨3031, 3039, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_224 :
    b6r1_00_evBoxOk 6 ⟨3039, 3047, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_225 :
    b6r1_00_evBoxOk 6 ⟨3047, 3055, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_226 :
    b6r1_00_evBoxOk 6 ⟨3055, 3063, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_227 :
    b6r1_00_evBoxOk 6 ⟨3063, 3071, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_228 :
    b6r1_00_evBoxOk 6 ⟨3071, 3079, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_229 :
    b6r1_00_evBoxOk 6 ⟨3079, 3087, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_230 :
    b6r1_00_evBoxOk 6 ⟨3087, 3095, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_231 :
    b6r1_00_evBoxOk 6 ⟨3095, 3103, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_232 :
    b6r1_00_evBoxOk 6 ⟨3103, 3111, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_233 :
    b6r1_00_evBoxOk 6 ⟨3111, 3119, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_234 :
    b6r1_00_evBoxOk 6 ⟨3119, 3127, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_235 :
    b6r1_00_evBoxOk 6 ⟨3127, 3135, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_236 :
    b6r1_00_evBoxOk 6 ⟨3135, 3143, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_237 :
    b6r1_00_evBoxOk 6 ⟨3143, 3151, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_238 :
    b6r1_00_evBoxOk 6 ⟨3151, 3159, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_239 :
    b6r1_00_evBoxOk 6 ⟨3159, 3167, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_240 :
    b6r1_00_evBoxOk 6 ⟨3167, 3175, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_241 :
    b6r1_00_evBoxOk 6 ⟨3175, 3183, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_242 :
    b6r1_00_evBoxOk 6 ⟨3183, 3191, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_243 :
    b6r1_00_evBoxOk 6 ⟨3191, 3199, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_244 :
    b6r1_00_evBoxOk 6 ⟨3199, 3207, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_245 :
    b6r1_00_evBoxOk 6 ⟨3207, 3215, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_246 :
    b6r1_00_evBoxOk 6 ⟨3215, 3223, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_247 :
    b6r1_00_evBoxOk 6 ⟨3223, 3231, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_248 :
    b6r1_00_evBoxOk 6 ⟨3231, 3239, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_249 :
    b6r1_00_evBoxOk 6 ⟨3239, 3255, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_250 :
    b6r1_00_evBoxOk 6 ⟨3255, 3271, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_251 :
    b6r1_00_evBoxOk 6 ⟨3271, 3287, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_252 :
    b6r1_00_evBoxOk 6 ⟨3287, 3303, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_253 :
    b6r1_00_evBoxOk 6 ⟨3303, 3319, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_254 :
    b6r1_00_evBoxOk 6 ⟨3319, 3335, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_255 :
    b6r1_00_evBoxOk 6 ⟨3335, 3351, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_256 :
    b6r1_00_evBoxOk 6 ⟨3351, 3367, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_257 :
    b6r1_00_evBoxOk 6 ⟨3367, 3383, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_258 :
    b6r1_00_evBoxOk 6 ⟨3383, 3399, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_259 :
    b6r1_00_evBoxOk 6 ⟨3399, 3415, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_260 :
    b6r1_00_evBoxOk 6 ⟨3415, 3431, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_261 :
    b6r1_00_evBoxOk 6 ⟨3431, 3447, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_262 :
    b6r1_00_evBoxOk 6 ⟨3447, 3463, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_263 :
    b6r1_00_evBoxOk 6 ⟨3463, 3479, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_264 :
    b6r1_00_evBoxOk 6 ⟨3479, 3495, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_265 :
    b6r1_00_evBoxOk 6 ⟨3495, 3511, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_266 :
    b6r1_00_evBoxOk 6 ⟨3511, 3527, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_267 :
    b6r1_00_evBoxOk 6 ⟨3527, 3559, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_268 :
    b6r1_00_evBoxOk 6 ⟨3559, 3591, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_269 :
    b6r1_00_evBoxOk 6 ⟨3591, 3623, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_270 :
    b6r1_00_evBoxOk 6 ⟨3623, 3655, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_271 :
    b6r1_00_evBoxOk 6 ⟨3655, 3687, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_272 :
    b6r1_00_evBoxOk 6 ⟨3687, 3719, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_273 :
    b6r1_00_evBoxOk 6 ⟨3719, 3751, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_274 :
    b6r1_00_evBoxOk 6 ⟨3751, 3783, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_275 :
    b6r1_00_evBoxOk 6 ⟨3783, 3815, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_276 :
    b6r1_00_evBoxOk 6 ⟨3815, 3847, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_277 :
    b6r1_00_evBoxOk 6 ⟨3847, 3879, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_278 :
    b6r1_00_evBoxOk 6 ⟨3879, 3911, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_279 :
    b6r1_00_evBoxOk 6 ⟨3911, 3943, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_280 :
    b6r1_00_evBoxOk 6 ⟨3943, 3975, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_281 :
    b6r1_00_evBoxOk 6 ⟨3975, 4007, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_282 :
    b6r1_00_evBoxOk 6 ⟨4007, 4039, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_283 :
    b6r1_00_evBoxOk 6 ⟨4039, 4103, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_284 :
    b6r1_00_evBoxOk 6 ⟨4103, 4167, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_285 :
    b6r1_00_evBoxOk 6 ⟨4167, 4231, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_286 :
    b6r1_00_evBoxOk 6 ⟨4231, 4295, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_287 :
    b6r1_00_evBoxOk 6 ⟨4295, 4359, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_288 :
    b6r1_00_evBoxOk 6 ⟨4359, 4423, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_289 :
    b6r1_00_evBoxOk 6 ⟨4423, 4487, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_290 :
    b6r1_00_evBoxOk 6 ⟨4487, 4551, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_291 :
    b6r1_00_evBoxOk 6 ⟨4551, 4615, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_292 :
    b6r1_00_evBoxOk 6 ⟨4615, 4679, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_293 :
    b6r1_00_evBoxOk 6 ⟨4679, 4743, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_294 :
    b6r1_00_evBoxOk 6 ⟨4743, 4807, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_295 :
    b6r1_00_evBoxOk 6 ⟨4807, 4871, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_296 :
    b6r1_00_evBoxOk 6 ⟨4871, 4935, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_297 :
    b6r1_00_evBoxOk 6 ⟨4935, 4999, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_298 :
    b6r1_00_evBoxOk 6 ⟨4999, 5127, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_299 :
    b6r1_00_evBoxOk 6 ⟨5127, 5255, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_300 :
    b6r1_00_evBoxOk 6 ⟨5255, 5383, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_301 :
    b6r1_00_evBoxOk 6 ⟨5383, 5511, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_302 :
    b6r1_00_evBoxOk 6 ⟨5511, 5639, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_303 :
    b6r1_00_evBoxOk 6 ⟨5639, 5767, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_304 :
    b6r1_00_evBoxOk 6 ⟨5767, 5895, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_305 :
    b6r1_00_evBoxOk 6 ⟨5895, 6023, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_306 :
    b6r1_00_evBoxOk 6 ⟨6023, 6151, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_307 :
    b6r1_00_evBoxOk 6 ⟨6151, 6279, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_308 :
    b6r1_00_evBoxOk 6 ⟨6279, 6407, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_309 :
    b6r1_00_evBoxOk 6 ⟨6407, 6535, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_310 :
    b6r1_00_evBoxOk 6 ⟨6535, 6663, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_311 :
    b6r1_00_evBoxOk 6 ⟨6663, 6791, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_312 :
    b6r1_00_evBoxOk 6 ⟨6791, 6919, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_313 :
    b6r1_00_evBoxOk 6 ⟨6919, 7047, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_314 :
    b6r1_00_evBoxOk 6 ⟨7047, 7303, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_315 :
    b6r1_00_evBoxOk 6 ⟨7303, 7559, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_316 :
    b6r1_00_evBoxOk 6 ⟨7559, 7815, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_317 :
    b6r1_00_evBoxOk 6 ⟨7815, 8071, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_318 :
    b6r1_00_evBoxOk 6 ⟨8071, 8327, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_319 :
    b6r1_00_evBoxOk 6 ⟨8327, 8583, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_320 :
    b6r1_00_evBoxOk 6 ⟨8583, 8839, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_321 :
    b6r1_00_evBoxOk 6 ⟨8839, 9095, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_322 :
    b6r1_00_evBoxOk 6 ⟨9095, 9351, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_323 :
    b6r1_00_evBoxOk 6 ⟨9351, 9607, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_324 :
    b6r1_00_evBoxOk 6 ⟨9607, 9863, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_325 :
    b6r1_00_evBoxOk 6 ⟨9863, 10119, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_326 :
    b6r1_00_evBoxOk 6 ⟨10119, 10375, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_327 :
    b6r1_00_evBoxOk 6 ⟨10375, 10631, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_328 :
    b6r1_00_evBoxOk 6 ⟨10631, 10887, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_329 :
    b6r1_00_evBoxOk 6 ⟨10887, 11143, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_330 :
    b6r1_00_evBoxOk 6 ⟨11143, 11399, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_331 :
    b6r1_00_evBoxOk 6 ⟨11399, 11911, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_332 :
    b6r1_00_evBoxOk 6 ⟨11911, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_00_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      2115 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      7 1 (b6r1_00_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_59 <|
  hr
private theorem b6r1_00_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      2471 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      2115 256 (b6r1_00_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_119 <|
  hr
private theorem b6r1_00_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      2719 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      2471 256 (b6r1_00_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_179 <|
  hr
private theorem b6r1_00_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      3167 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      2719 256 (b6r1_00_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_239 <|
  hr
private theorem b6r1_00_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      5255 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      3167 256 (b6r1_00_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_299 <|
  hr
private theorem b6r1_00_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      5255 256 b6r1_00_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_00_ev6_332 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r1_00_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_m11 b6r1_00_m12 b6r1_00_m22
      b6r1_00_m11Col b6r1_00_m12Col b6r1_00_m22Col
      b6r1_00_hsI b6r1_00_hσI b6r1_00_heI
      6 48 1
      7 1 b6r1_00_ev6_boxes = true :=
  b6r1_00_ev6_ok_s0 <|
  b6r1_00_ev6_ok_s1 <|
  b6r1_00_ev6_ok_s2 <|
  b6r1_00_ev6_ok_s3 <|
  b6r1_00_ev6_ok_s4 <|
  b6r1_00_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
