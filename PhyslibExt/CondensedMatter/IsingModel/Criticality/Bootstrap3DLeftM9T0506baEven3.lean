/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baCore

/-!
# Mixed Even Chunk 3 for `[0.5165,0.51675]x[1.393,1.3935]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t05_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_06ba_ev6_0 :
    m9t05_06ba_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_1 :
    m9t05_06ba_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_2 :
    m9t05_06ba_evBoxOk 6 ⟨897, 898, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_3 :
    m9t05_06ba_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_4 :
    m9t05_06ba_evBoxOk 6 ⟨1797, 1798, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_5 :
    m9t05_06ba_evBoxOk 6 ⟨1798, 1799, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_6 :
    m9t05_06ba_evBoxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_7 :
    m9t05_06ba_evBoxOk 6 ⟨1800, 1801, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_8 :
    m9t05_06ba_evBoxOk 6 ⟨1801, 1802, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_9 :
    m9t05_06ba_evBoxOk 6 ⟨1802, 1803, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_10 :
    m9t05_06ba_evBoxOk 6 ⟨1803, 1804, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_11 :
    m9t05_06ba_evBoxOk 6 ⟨1804, 1805, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_12 :
    m9t05_06ba_evBoxOk 6 ⟨1805, 1807, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_13 :
    m9t05_06ba_evBoxOk 6 ⟨1807, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_14 :
    m9t05_06ba_evBoxOk 6 ⟨1809, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_15 :
    m9t05_06ba_evBoxOk 6 ⟨1811, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_16 :
    m9t05_06ba_evBoxOk 6 ⟨1813, 1815, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_17 :
    m9t05_06ba_evBoxOk 6 ⟨1815, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_18 :
    m9t05_06ba_evBoxOk 6 ⟨1817, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_19 :
    m9t05_06ba_evBoxOk 6 ⟨1819, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_20 :
    m9t05_06ba_evBoxOk 6 ⟨1823, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_21 :
    m9t05_06ba_evBoxOk 6 ⟨1827, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_22 :
    m9t05_06ba_evBoxOk 6 ⟨1831, 1835, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_23 :
    m9t05_06ba_evBoxOk 6 ⟨1835, 1839, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_24 :
    m9t05_06ba_evBoxOk 6 ⟨1839, 1843, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_25 :
    m9t05_06ba_evBoxOk 6 ⟨1843, 1847, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_26 :
    m9t05_06ba_evBoxOk 6 ⟨1847, 1851, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_27 :
    m9t05_06ba_evBoxOk 6 ⟨1851, 1855, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_28 :
    m9t05_06ba_evBoxOk 6 ⟨1855, 1859, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_29 :
    m9t05_06ba_evBoxOk 6 ⟨1859, 1863, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_30 :
    m9t05_06ba_evBoxOk 6 ⟨1863, 1867, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_31 :
    m9t05_06ba_evBoxOk 6 ⟨1867, 1875, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_32 :
    m9t05_06ba_evBoxOk 6 ⟨1875, 1883, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_33 :
    m9t05_06ba_evBoxOk 6 ⟨1883, 1891, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_34 :
    m9t05_06ba_evBoxOk 6 ⟨1891, 1899, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_35 :
    m9t05_06ba_evBoxOk 6 ⟨1899, 1907, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_36 :
    m9t05_06ba_evBoxOk 6 ⟨1907, 1915, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_37 :
    m9t05_06ba_evBoxOk 6 ⟨1915, 1923, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_38 :
    m9t05_06ba_evBoxOk 6 ⟨1923, 1931, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_39 :
    m9t05_06ba_evBoxOk 6 ⟨1931, 1939, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_40 :
    m9t05_06ba_evBoxOk 6 ⟨1939, 1947, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_41 :
    m9t05_06ba_evBoxOk 6 ⟨1947, 1955, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_42 :
    m9t05_06ba_evBoxOk 6 ⟨1955, 1963, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_43 :
    m9t05_06ba_evBoxOk 6 ⟨1963, 1971, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_44 :
    m9t05_06ba_evBoxOk 6 ⟨1971, 1979, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_45 :
    m9t05_06ba_evBoxOk 6 ⟨1979, 1987, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_46 :
    m9t05_06ba_evBoxOk 6 ⟨1987, 1995, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_47 :
    m9t05_06ba_evBoxOk 6 ⟨1995, 2003, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_48 :
    m9t05_06ba_evBoxOk 6 ⟨2003, 2011, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_49 :
    m9t05_06ba_evBoxOk 6 ⟨2011, 2019, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_50 :
    m9t05_06ba_evBoxOk 6 ⟨2019, 2027, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_51 :
    m9t05_06ba_evBoxOk 6 ⟨2027, 2035, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_52 :
    m9t05_06ba_evBoxOk 6 ⟨2035, 2043, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_53 :
    m9t05_06ba_evBoxOk 6 ⟨2043, 2051, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_54 :
    m9t05_06ba_evBoxOk 6 ⟨2051, 2059, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_55 :
    m9t05_06ba_evBoxOk 6 ⟨2059, 2067, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_56 :
    m9t05_06ba_evBoxOk 6 ⟨2067, 2075, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_57 :
    m9t05_06ba_evBoxOk 6 ⟨2075, 2083, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_58 :
    m9t05_06ba_evBoxOk 6 ⟨2083, 2091, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_59 :
    m9t05_06ba_evBoxOk 6 ⟨2091, 2099, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_60 :
    m9t05_06ba_evBoxOk 6 ⟨2099, 2107, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_61 :
    m9t05_06ba_evBoxOk 6 ⟨2107, 2115, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_62 :
    m9t05_06ba_evBoxOk 6 ⟨2115, 2123, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_63 :
    m9t05_06ba_evBoxOk 6 ⟨2123, 2131, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_64 :
    m9t05_06ba_evBoxOk 6 ⟨2131, 2139, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_65 :
    m9t05_06ba_evBoxOk 6 ⟨2139, 2147, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_66 :
    m9t05_06ba_evBoxOk 6 ⟨2147, 2155, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_67 :
    m9t05_06ba_evBoxOk 6 ⟨2155, 2159, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_68 :
    m9t05_06ba_evBoxOk 6 ⟨2159, 2163, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_69 :
    m9t05_06ba_evBoxOk 6 ⟨2163, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_70 :
    m9t05_06ba_evBoxOk 6 ⟨2167, 2171, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_71 :
    m9t05_06ba_evBoxOk 6 ⟨2171, 2175, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_72 :
    m9t05_06ba_evBoxOk 6 ⟨2175, 2179, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_73 :
    m9t05_06ba_evBoxOk 6 ⟨2179, 2183, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_74 :
    m9t05_06ba_evBoxOk 6 ⟨2183, 2187, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_75 :
    m9t05_06ba_evBoxOk 6 ⟨2187, 2191, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_76 :
    m9t05_06ba_evBoxOk 6 ⟨2191, 2195, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_77 :
    m9t05_06ba_evBoxOk 6 ⟨2195, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_78 :
    m9t05_06ba_evBoxOk 6 ⟨2199, 2203, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_79 :
    m9t05_06ba_evBoxOk 6 ⟨2203, 2207, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_80 :
    m9t05_06ba_evBoxOk 6 ⟨2207, 2211, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_81 :
    m9t05_06ba_evBoxOk 6 ⟨2211, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_82 :
    m9t05_06ba_evBoxOk 6 ⟨2215, 2219, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_83 :
    m9t05_06ba_evBoxOk 6 ⟨2219, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_84 :
    m9t05_06ba_evBoxOk 6 ⟨2223, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_85 :
    m9t05_06ba_evBoxOk 6 ⟨2227, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_86 :
    m9t05_06ba_evBoxOk 6 ⟨2231, 2235, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_87 :
    m9t05_06ba_evBoxOk 6 ⟨2235, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_88 :
    m9t05_06ba_evBoxOk 6 ⟨2239, 2243, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_89 :
    m9t05_06ba_evBoxOk 6 ⟨2243, 2247, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_90 :
    m9t05_06ba_evBoxOk 6 ⟨2247, 2251, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_91 :
    m9t05_06ba_evBoxOk 6 ⟨2251, 2255, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_92 :
    m9t05_06ba_evBoxOk 6 ⟨2255, 2259, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_93 :
    m9t05_06ba_evBoxOk 6 ⟨2259, 2263, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_94 :
    m9t05_06ba_evBoxOk 6 ⟨2263, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_95 :
    m9t05_06ba_evBoxOk 6 ⟨2267, 2271, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_96 :
    m9t05_06ba_evBoxOk 6 ⟨2271, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_97 :
    m9t05_06ba_evBoxOk 6 ⟨2275, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_98 :
    m9t05_06ba_evBoxOk 6 ⟨2279, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_99 :
    m9t05_06ba_evBoxOk 6 ⟨2283, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_100 :
    m9t05_06ba_evBoxOk 6 ⟨2287, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_101 :
    m9t05_06ba_evBoxOk 6 ⟨2291, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_102 :
    m9t05_06ba_evBoxOk 6 ⟨2295, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_103 :
    m9t05_06ba_evBoxOk 6 ⟨2299, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_104 :
    m9t05_06ba_evBoxOk 6 ⟨2303, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_105 :
    m9t05_06ba_evBoxOk 6 ⟨2307, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_106 :
    m9t05_06ba_evBoxOk 6 ⟨2311, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_107 :
    m9t05_06ba_evBoxOk 6 ⟨2315, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_108 :
    m9t05_06ba_evBoxOk 6 ⟨2319, 2327, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_109 :
    m9t05_06ba_evBoxOk 6 ⟨2327, 2335, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_110 :
    m9t05_06ba_evBoxOk 6 ⟨2335, 2343, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_111 :
    m9t05_06ba_evBoxOk 6 ⟨2343, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_112 :
    m9t05_06ba_evBoxOk 6 ⟨2351, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_113 :
    m9t05_06ba_evBoxOk 6 ⟨2359, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_114 :
    m9t05_06ba_evBoxOk 6 ⟨2367, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_115 :
    m9t05_06ba_evBoxOk 6 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_116 :
    m9t05_06ba_evBoxOk 6 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_117 :
    m9t05_06ba_evBoxOk 6 ⟨2391, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_118 :
    m9t05_06ba_evBoxOk 6 ⟨2399, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_119 :
    m9t05_06ba_evBoxOk 6 ⟨2407, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_120 :
    m9t05_06ba_evBoxOk 6 ⟨2415, 2423, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_121 :
    m9t05_06ba_evBoxOk 6 ⟨2423, 2431, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_122 :
    m9t05_06ba_evBoxOk 6 ⟨2431, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_123 :
    m9t05_06ba_evBoxOk 6 ⟨2439, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_124 :
    m9t05_06ba_evBoxOk 6 ⟨2447, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_125 :
    m9t05_06ba_evBoxOk 6 ⟨2455, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_126 :
    m9t05_06ba_evBoxOk 6 ⟨2463, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_127 :
    m9t05_06ba_evBoxOk 6 ⟨2471, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_128 :
    m9t05_06ba_evBoxOk 6 ⟨2479, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_129 :
    m9t05_06ba_evBoxOk 6 ⟨2487, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_130 :
    m9t05_06ba_evBoxOk 6 ⟨2495, 2503, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_131 :
    m9t05_06ba_evBoxOk 6 ⟨2503, 2511, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_132 :
    m9t05_06ba_evBoxOk 6 ⟨2511, 2519, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_133 :
    m9t05_06ba_evBoxOk 6 ⟨2519, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_134 :
    m9t05_06ba_evBoxOk 6 ⟨2527, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_135 :
    m9t05_06ba_evBoxOk 6 ⟨2535, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_136 :
    m9t05_06ba_evBoxOk 6 ⟨2543, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_137 :
    m9t05_06ba_evBoxOk 6 ⟨2551, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_138 :
    m9t05_06ba_evBoxOk 6 ⟨2559, 2567, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_139 :
    m9t05_06ba_evBoxOk 6 ⟨2567, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_140 :
    m9t05_06ba_evBoxOk 6 ⟨2575, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_141 :
    m9t05_06ba_evBoxOk 6 ⟨2583, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_142 :
    m9t05_06ba_evBoxOk 6 ⟨2591, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_143 :
    m9t05_06ba_evBoxOk 6 ⟨2599, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_144 :
    m9t05_06ba_evBoxOk 6 ⟨2607, 2615, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_145 :
    m9t05_06ba_evBoxOk 6 ⟨2615, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_146 :
    m9t05_06ba_evBoxOk 6 ⟨2619, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_147 :
    m9t05_06ba_evBoxOk 6 ⟨2623, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_148 :
    m9t05_06ba_evBoxOk 6 ⟨2627, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_149 :
    m9t05_06ba_evBoxOk 6 ⟨2631, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_150 :
    m9t05_06ba_evBoxOk 6 ⟨2635, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_151 :
    m9t05_06ba_evBoxOk 6 ⟨2639, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_152 :
    m9t05_06ba_evBoxOk 6 ⟨2643, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_153 :
    m9t05_06ba_evBoxOk 6 ⟨2647, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_154 :
    m9t05_06ba_evBoxOk 6 ⟨2651, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_155 :
    m9t05_06ba_evBoxOk 6 ⟨2655, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_156 :
    m9t05_06ba_evBoxOk 6 ⟨2659, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_157 :
    m9t05_06ba_evBoxOk 6 ⟨2663, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_158 :
    m9t05_06ba_evBoxOk 6 ⟨2667, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_159 :
    m9t05_06ba_evBoxOk 6 ⟨2671, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_160 :
    m9t05_06ba_evBoxOk 6 ⟨2675, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_161 :
    m9t05_06ba_evBoxOk 6 ⟨2679, 2683, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_162 :
    m9t05_06ba_evBoxOk 6 ⟨2683, 2687, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_163 :
    m9t05_06ba_evBoxOk 6 ⟨2687, 2691, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_164 :
    m9t05_06ba_evBoxOk 6 ⟨2691, 2695, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_165 :
    m9t05_06ba_evBoxOk 6 ⟨2695, 2699, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_166 :
    m9t05_06ba_evBoxOk 6 ⟨2699, 2703, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_167 :
    m9t05_06ba_evBoxOk 6 ⟨2703, 2707, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_168 :
    m9t05_06ba_evBoxOk 6 ⟨2707, 2711, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_169 :
    m9t05_06ba_evBoxOk 6 ⟨2711, 2715, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_170 :
    m9t05_06ba_evBoxOk 6 ⟨2715, 2719, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_171 :
    m9t05_06ba_evBoxOk 6 ⟨2719, 2723, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_172 :
    m9t05_06ba_evBoxOk 6 ⟨2723, 2727, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_173 :
    m9t05_06ba_evBoxOk 6 ⟨2727, 2731, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_174 :
    m9t05_06ba_evBoxOk 6 ⟨2731, 2735, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_175 :
    m9t05_06ba_evBoxOk 6 ⟨2735, 2739, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_176 :
    m9t05_06ba_evBoxOk 6 ⟨2739, 2743, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_177 :
    m9t05_06ba_evBoxOk 6 ⟨2743, 2747, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_178 :
    m9t05_06ba_evBoxOk 6 ⟨2747, 2751, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_179 :
    m9t05_06ba_evBoxOk 6 ⟨2751, 2755, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_180 :
    m9t05_06ba_evBoxOk 6 ⟨2755, 2759, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_181 :
    m9t05_06ba_evBoxOk 6 ⟨2759, 2763, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_182 :
    m9t05_06ba_evBoxOk 6 ⟨2763, 2767, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_183 :
    m9t05_06ba_evBoxOk 6 ⟨2767, 2771, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_184 :
    m9t05_06ba_evBoxOk 6 ⟨2771, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_185 :
    m9t05_06ba_evBoxOk 6 ⟨2775, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_186 :
    m9t05_06ba_evBoxOk 6 ⟨2779, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_187 :
    m9t05_06ba_evBoxOk 6 ⟨2783, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_188 :
    m9t05_06ba_evBoxOk 6 ⟨2787, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_189 :
    m9t05_06ba_evBoxOk 6 ⟨2791, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_190 :
    m9t05_06ba_evBoxOk 6 ⟨2795, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_191 :
    m9t05_06ba_evBoxOk 6 ⟨2799, 2803, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_192 :
    m9t05_06ba_evBoxOk 6 ⟨2803, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_193 :
    m9t05_06ba_evBoxOk 6 ⟨2807, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_194 :
    m9t05_06ba_evBoxOk 6 ⟨2811, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_195 :
    m9t05_06ba_evBoxOk 6 ⟨2815, 2819, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_196 :
    m9t05_06ba_evBoxOk 6 ⟨2819, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_197 :
    m9t05_06ba_evBoxOk 6 ⟨2823, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_198 :
    m9t05_06ba_evBoxOk 6 ⟨2827, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_199 :
    m9t05_06ba_evBoxOk 6 ⟨2831, 2839, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_200 :
    m9t05_06ba_evBoxOk 6 ⟨2839, 2847, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_201 :
    m9t05_06ba_evBoxOk 6 ⟨2847, 2855, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_202 :
    m9t05_06ba_evBoxOk 6 ⟨2855, 2863, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_203 :
    m9t05_06ba_evBoxOk 6 ⟨2863, 2871, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_204 :
    m9t05_06ba_evBoxOk 6 ⟨2871, 2879, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_205 :
    m9t05_06ba_evBoxOk 6 ⟨2879, 2887, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_206 :
    m9t05_06ba_evBoxOk 6 ⟨2887, 2895, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_207 :
    m9t05_06ba_evBoxOk 6 ⟨2895, 2903, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_208 :
    m9t05_06ba_evBoxOk 6 ⟨2903, 2911, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_209 :
    m9t05_06ba_evBoxOk 6 ⟨2911, 2919, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_210 :
    m9t05_06ba_evBoxOk 6 ⟨2919, 2927, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_211 :
    m9t05_06ba_evBoxOk 6 ⟨2927, 2935, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_212 :
    m9t05_06ba_evBoxOk 6 ⟨2935, 2943, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_213 :
    m9t05_06ba_evBoxOk 6 ⟨2943, 2951, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_214 :
    m9t05_06ba_evBoxOk 6 ⟨2951, 2959, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_215 :
    m9t05_06ba_evBoxOk 6 ⟨2959, 2967, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_216 :
    m9t05_06ba_evBoxOk 6 ⟨2967, 2975, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_217 :
    m9t05_06ba_evBoxOk 6 ⟨2975, 2983, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_218 :
    m9t05_06ba_evBoxOk 6 ⟨2983, 2991, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_219 :
    m9t05_06ba_evBoxOk 6 ⟨2991, 2999, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_220 :
    m9t05_06ba_evBoxOk 6 ⟨2999, 3015, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_221 :
    m9t05_06ba_evBoxOk 6 ⟨3015, 3031, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_222 :
    m9t05_06ba_evBoxOk 6 ⟨3031, 3047, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_223 :
    m9t05_06ba_evBoxOk 6 ⟨3047, 3063, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_224 :
    m9t05_06ba_evBoxOk 6 ⟨3063, 3079, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_225 :
    m9t05_06ba_evBoxOk 6 ⟨3079, 3095, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_226 :
    m9t05_06ba_evBoxOk 6 ⟨3095, 3111, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_227 :
    m9t05_06ba_evBoxOk 6 ⟨3111, 3127, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_228 :
    m9t05_06ba_evBoxOk 6 ⟨3127, 3143, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_229 :
    m9t05_06ba_evBoxOk 6 ⟨3143, 3159, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_230 :
    m9t05_06ba_evBoxOk 6 ⟨3159, 3175, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_231 :
    m9t05_06ba_evBoxOk 6 ⟨3175, 3191, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_232 :
    m9t05_06ba_evBoxOk 6 ⟨3191, 3207, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_233 :
    m9t05_06ba_evBoxOk 6 ⟨3207, 3223, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_234 :
    m9t05_06ba_evBoxOk 6 ⟨3223, 3239, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_235 :
    m9t05_06ba_evBoxOk 6 ⟨3239, 3255, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_236 :
    m9t05_06ba_evBoxOk 6 ⟨3255, 3271, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_237 :
    m9t05_06ba_evBoxOk 6 ⟨3271, 3287, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_238 :
    m9t05_06ba_evBoxOk 6 ⟨3287, 3303, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_239 :
    m9t05_06ba_evBoxOk 6 ⟨3303, 3319, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_240 :
    m9t05_06ba_evBoxOk 6 ⟨3319, 3351, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_241 :
    m9t05_06ba_evBoxOk 6 ⟨3351, 3383, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_242 :
    m9t05_06ba_evBoxOk 6 ⟨3383, 3415, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_243 :
    m9t05_06ba_evBoxOk 6 ⟨3415, 3447, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_244 :
    m9t05_06ba_evBoxOk 6 ⟨3447, 3479, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_245 :
    m9t05_06ba_evBoxOk 6 ⟨3479, 3511, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_246 :
    m9t05_06ba_evBoxOk 6 ⟨3511, 3543, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_247 :
    m9t05_06ba_evBoxOk 6 ⟨3543, 3575, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_248 :
    m9t05_06ba_evBoxOk 6 ⟨3575, 3607, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_249 :
    m9t05_06ba_evBoxOk 6 ⟨3607, 3639, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_250 :
    m9t05_06ba_evBoxOk 6 ⟨3639, 3671, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_251 :
    m9t05_06ba_evBoxOk 6 ⟨3671, 3703, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_252 :
    m9t05_06ba_evBoxOk 6 ⟨3703, 3735, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_253 :
    m9t05_06ba_evBoxOk 6 ⟨3735, 3767, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_254 :
    m9t05_06ba_evBoxOk 6 ⟨3767, 3799, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_255 :
    m9t05_06ba_evBoxOk 6 ⟨3799, 3831, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_256 :
    m9t05_06ba_evBoxOk 6 ⟨3831, 3863, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_257 :
    m9t05_06ba_evBoxOk 6 ⟨3863, 3895, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_258 :
    m9t05_06ba_evBoxOk 6 ⟨3895, 3959, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_259 :
    m9t05_06ba_evBoxOk 6 ⟨3959, 4023, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_260 :
    m9t05_06ba_evBoxOk 6 ⟨4023, 4087, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_261 :
    m9t05_06ba_evBoxOk 6 ⟨4087, 4151, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_262 :
    m9t05_06ba_evBoxOk 6 ⟨4151, 4215, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_263 :
    m9t05_06ba_evBoxOk 6 ⟨4215, 4279, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_264 :
    m9t05_06ba_evBoxOk 6 ⟨4279, 4343, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_265 :
    m9t05_06ba_evBoxOk 6 ⟨4343, 4407, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_266 :
    m9t05_06ba_evBoxOk 6 ⟨4407, 4471, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_267 :
    m9t05_06ba_evBoxOk 6 ⟨4471, 4535, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_268 :
    m9t05_06ba_evBoxOk 6 ⟨4535, 4599, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_269 :
    m9t05_06ba_evBoxOk 6 ⟨4599, 4663, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_270 :
    m9t05_06ba_evBoxOk 6 ⟨4663, 4727, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_271 :
    m9t05_06ba_evBoxOk 6 ⟨4727, 4791, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_272 :
    m9t05_06ba_evBoxOk 6 ⟨4791, 4855, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_273 :
    m9t05_06ba_evBoxOk 6 ⟨4855, 4983, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_274 :
    m9t05_06ba_evBoxOk 6 ⟨4983, 5111, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_275 :
    m9t05_06ba_evBoxOk 6 ⟨5111, 5239, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_276 :
    m9t05_06ba_evBoxOk 6 ⟨5239, 5367, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_277 :
    m9t05_06ba_evBoxOk 6 ⟨5367, 5495, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_278 :
    m9t05_06ba_evBoxOk 6 ⟨5495, 5623, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_279 :
    m9t05_06ba_evBoxOk 6 ⟨5623, 5751, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_280 :
    m9t05_06ba_evBoxOk 6 ⟨5751, 5879, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_281 :
    m9t05_06ba_evBoxOk 6 ⟨5879, 6007, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_282 :
    m9t05_06ba_evBoxOk 6 ⟨6007, 6135, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_283 :
    m9t05_06ba_evBoxOk 6 ⟨6135, 6263, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_284 :
    m9t05_06ba_evBoxOk 6 ⟨6263, 6391, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_285 :
    m9t05_06ba_evBoxOk 6 ⟨6391, 6519, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_286 :
    m9t05_06ba_evBoxOk 6 ⟨6519, 6647, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_287 :
    m9t05_06ba_evBoxOk 6 ⟨6647, 6903, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_288 :
    m9t05_06ba_evBoxOk 6 ⟨6903, 7159, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_289 :
    m9t05_06ba_evBoxOk 6 ⟨7159, 7415, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_290 :
    m9t05_06ba_evBoxOk 6 ⟨7415, 7671, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_291 :
    m9t05_06ba_evBoxOk 6 ⟨7671, 7927, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_292 :
    m9t05_06ba_evBoxOk 6 ⟨7927, 8183, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_293 :
    m9t05_06ba_evBoxOk 6 ⟨8183, 8439, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_294 :
    m9t05_06ba_evBoxOk 6 ⟨8439, 8695, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_295 :
    m9t05_06ba_evBoxOk 6 ⟨8695, 8951, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_296 :
    m9t05_06ba_evBoxOk 6 ⟨8951, 9207, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_297 :
    m9t05_06ba_evBoxOk 6 ⟨9207, 9463, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_298 :
    m9t05_06ba_evBoxOk 6 ⟨9463, 9719, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_299 :
    m9t05_06ba_evBoxOk 6 ⟨9719, 9975, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_300 :
    m9t05_06ba_evBoxOk 6 ⟨9975, 10231, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_301 :
    m9t05_06ba_evBoxOk 6 ⟨10231, 10487, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_302 :
    m9t05_06ba_evBoxOk 6 ⟨10487, 10743, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_303 :
    m9t05_06ba_evBoxOk 6 ⟨10743, 10999, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_304 :
    m9t05_06ba_evBoxOk 6 ⟨10999, 11511, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_305 :
    m9t05_06ba_evBoxOk 6 ⟨23022, 23799, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_306 :
    m9t05_06ba_evBoxOk 6 ⟨23799, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      2099 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      7 1 (m9t05_06ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_59 <|
  hr
private theorem m9t05_06ba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      2415 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      2099 256 (m9t05_06ba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_119 <|
  hr
private theorem m9t05_06ba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      2755 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      2415 256 (m9t05_06ba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_179 <|
  hr
private theorem m9t05_06ba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      3319 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      2755 256 (m9t05_06ba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_239 <|
  hr
private theorem m9t05_06ba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      9975 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      3319 256 (m9t05_06ba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_299 <|
  hr
private theorem m9t05_06ba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      9975 256 m9t05_06ba_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_ev6_306 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t05_06ba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_m11 m9t05_06ba_m12 m9t05_06ba_m22
      m9t05_06ba_m11Col m9t05_06ba_m12Col m9t05_06ba_m22Col
      m9t05_06ba_hsI m9t05_06ba_hσI m9t05_06ba_heI
      6 48 1
      7 1 m9t05_06ba_ev6_boxes = true :=
  m9t05_06ba_ev6_ok_s0 <|
  m9t05_06ba_ev6_ok_s1 <|
  m9t05_06ba_ev6_ok_s2 <|
  m9t05_06ba_ev6_ok_s3 <|
  m9t05_06ba_ev6_ok_s4 <|
  m9t05_06ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
