/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A00Core

/-!
# Mixed Even Chunk 3 for `[0.517,0.51735]x[1.3975,1.398]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r2a_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_00_ev6_0 :
    b6r2a_00_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_1 :
    b6r2a_00_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_2 :
    b6r2a_00_evBoxOk 6 ⟨1794, 1795, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_3 :
    b6r2a_00_evBoxOk 6 ⟨1795, 1796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_4 :
    b6r2a_00_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_5 :
    b6r2a_00_evBoxOk 6 ⟨1797, 1798, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_6 :
    b6r2a_00_evBoxOk 6 ⟨1798, 1799, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_7 :
    b6r2a_00_evBoxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_8 :
    b6r2a_00_evBoxOk 6 ⟨1800, 1801, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_9 :
    b6r2a_00_evBoxOk 6 ⟨1801, 1802, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_10 :
    b6r2a_00_evBoxOk 6 ⟨1802, 1803, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_11 :
    b6r2a_00_evBoxOk 6 ⟨1803, 1805, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_12 :
    b6r2a_00_evBoxOk 6 ⟨1805, 1807, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_13 :
    b6r2a_00_evBoxOk 6 ⟨1807, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_14 :
    b6r2a_00_evBoxOk 6 ⟨1809, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_15 :
    b6r2a_00_evBoxOk 6 ⟨1811, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_16 :
    b6r2a_00_evBoxOk 6 ⟨1813, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_17 :
    b6r2a_00_evBoxOk 6 ⟨1817, 1821, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_18 :
    b6r2a_00_evBoxOk 6 ⟨1821, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_19 :
    b6r2a_00_evBoxOk 6 ⟨1825, 1829, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_20 :
    b6r2a_00_evBoxOk 6 ⟨1829, 1833, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_21 :
    b6r2a_00_evBoxOk 6 ⟨1833, 1837, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_22 :
    b6r2a_00_evBoxOk 6 ⟨1837, 1841, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_23 :
    b6r2a_00_evBoxOk 6 ⟨1841, 1845, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_24 :
    b6r2a_00_evBoxOk 6 ⟨1845, 1849, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_25 :
    b6r2a_00_evBoxOk 6 ⟨1849, 1853, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_26 :
    b6r2a_00_evBoxOk 6 ⟨1853, 1861, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_27 :
    b6r2a_00_evBoxOk 6 ⟨1861, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_28 :
    b6r2a_00_evBoxOk 6 ⟨1869, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_29 :
    b6r2a_00_evBoxOk 6 ⟨1877, 1885, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_30 :
    b6r2a_00_evBoxOk 6 ⟨1885, 1893, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_31 :
    b6r2a_00_evBoxOk 6 ⟨1893, 1901, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_32 :
    b6r2a_00_evBoxOk 6 ⟨1901, 1909, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_33 :
    b6r2a_00_evBoxOk 6 ⟨1909, 1917, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_34 :
    b6r2a_00_evBoxOk 6 ⟨1917, 1925, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_35 :
    b6r2a_00_evBoxOk 6 ⟨1925, 1933, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_36 :
    b6r2a_00_evBoxOk 6 ⟨1933, 1941, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_37 :
    b6r2a_00_evBoxOk 6 ⟨1941, 1949, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_38 :
    b6r2a_00_evBoxOk 6 ⟨1949, 1957, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_39 :
    b6r2a_00_evBoxOk 6 ⟨1957, 1965, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_40 :
    b6r2a_00_evBoxOk 6 ⟨1965, 1973, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_41 :
    b6r2a_00_evBoxOk 6 ⟨1973, 1981, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_42 :
    b6r2a_00_evBoxOk 6 ⟨1981, 1989, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_43 :
    b6r2a_00_evBoxOk 6 ⟨1989, 1997, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_44 :
    b6r2a_00_evBoxOk 6 ⟨1997, 2005, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_45 :
    b6r2a_00_evBoxOk 6 ⟨2005, 2013, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_46 :
    b6r2a_00_evBoxOk 6 ⟨2013, 2021, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_47 :
    b6r2a_00_evBoxOk 6 ⟨2021, 2029, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_48 :
    b6r2a_00_evBoxOk 6 ⟨2029, 2037, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_49 :
    b6r2a_00_evBoxOk 6 ⟨2037, 2045, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_50 :
    b6r2a_00_evBoxOk 6 ⟨2045, 2053, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_51 :
    b6r2a_00_evBoxOk 6 ⟨2053, 2061, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_52 :
    b6r2a_00_evBoxOk 6 ⟨2061, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_53 :
    b6r2a_00_evBoxOk 6 ⟨2065, 2069, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_54 :
    b6r2a_00_evBoxOk 6 ⟨2069, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_55 :
    b6r2a_00_evBoxOk 6 ⟨2073, 2077, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_56 :
    b6r2a_00_evBoxOk 6 ⟨2077, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_57 :
    b6r2a_00_evBoxOk 6 ⟨2081, 2085, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_58 :
    b6r2a_00_evBoxOk 6 ⟨2085, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_59 :
    b6r2a_00_evBoxOk 6 ⟨2089, 2093, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_60 :
    b6r2a_00_evBoxOk 6 ⟨2093, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_61 :
    b6r2a_00_evBoxOk 6 ⟨2097, 2101, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_62 :
    b6r2a_00_evBoxOk 6 ⟨2101, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_63 :
    b6r2a_00_evBoxOk 6 ⟨2105, 2109, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_64 :
    b6r2a_00_evBoxOk 6 ⟨2109, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_65 :
    b6r2a_00_evBoxOk 6 ⟨2113, 2117, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_66 :
    b6r2a_00_evBoxOk 6 ⟨2117, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_67 :
    b6r2a_00_evBoxOk 6 ⟨2121, 2125, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_68 :
    b6r2a_00_evBoxOk 6 ⟨2125, 2129, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_69 :
    b6r2a_00_evBoxOk 6 ⟨2129, 2133, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_70 :
    b6r2a_00_evBoxOk 6 ⟨2133, 2137, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_71 :
    b6r2a_00_evBoxOk 6 ⟨2137, 2141, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_72 :
    b6r2a_00_evBoxOk 6 ⟨2141, 2145, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_73 :
    b6r2a_00_evBoxOk 6 ⟨2145, 2147, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_74 :
    b6r2a_00_evBoxOk 6 ⟨2147, 2149, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_75 :
    b6r2a_00_evBoxOk 6 ⟨2149, 2151, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_76 :
    b6r2a_00_evBoxOk 6 ⟨2151, 2153, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_77 :
    b6r2a_00_evBoxOk 6 ⟨2153, 2155, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_78 :
    b6r2a_00_evBoxOk 6 ⟨2155, 2157, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_79 :
    b6r2a_00_evBoxOk 6 ⟨2157, 2159, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_80 :
    b6r2a_00_evBoxOk 6 ⟨2159, 2161, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_81 :
    b6r2a_00_evBoxOk 6 ⟨2161, 2163, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_82 :
    b6r2a_00_evBoxOk 6 ⟨2163, 2165, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_83 :
    b6r2a_00_evBoxOk 6 ⟨2165, 2167, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_84 :
    b6r2a_00_evBoxOk 6 ⟨2167, 2169, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_85 :
    b6r2a_00_evBoxOk 6 ⟨2169, 2171, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_86 :
    b6r2a_00_evBoxOk 6 ⟨2171, 2173, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_87 :
    b6r2a_00_evBoxOk 6 ⟨2173, 2175, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_88 :
    b6r2a_00_evBoxOk 6 ⟨2175, 2177, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_89 :
    b6r2a_00_evBoxOk 6 ⟨2177, 2179, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_90 :
    b6r2a_00_evBoxOk 6 ⟨2179, 2181, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_91 :
    b6r2a_00_evBoxOk 6 ⟨2181, 2183, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_92 :
    b6r2a_00_evBoxOk 6 ⟨2183, 2185, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_93 :
    b6r2a_00_evBoxOk 6 ⟨2185, 2187, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_94 :
    b6r2a_00_evBoxOk 6 ⟨2187, 2189, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_95 :
    b6r2a_00_evBoxOk 6 ⟨2189, 2191, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_96 :
    b6r2a_00_evBoxOk 6 ⟨2191, 2193, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_97 :
    b6r2a_00_evBoxOk 6 ⟨2193, 2195, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_98 :
    b6r2a_00_evBoxOk 6 ⟨2195, 2197, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_99 :
    b6r2a_00_evBoxOk 6 ⟨2197, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_100 :
    b6r2a_00_evBoxOk 6 ⟨2199, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_101 :
    b6r2a_00_evBoxOk 6 ⟨2201, 2205, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_102 :
    b6r2a_00_evBoxOk 6 ⟨2205, 2209, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_103 :
    b6r2a_00_evBoxOk 6 ⟨2209, 2213, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_104 :
    b6r2a_00_evBoxOk 6 ⟨2213, 2217, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_105 :
    b6r2a_00_evBoxOk 6 ⟨2217, 2221, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_106 :
    b6r2a_00_evBoxOk 6 ⟨2221, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_107 :
    b6r2a_00_evBoxOk 6 ⟨2225, 2229, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_108 :
    b6r2a_00_evBoxOk 6 ⟨2229, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_109 :
    b6r2a_00_evBoxOk 6 ⟨2233, 2237, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_110 :
    b6r2a_00_evBoxOk 6 ⟨2237, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_111 :
    b6r2a_00_evBoxOk 6 ⟨2241, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_112 :
    b6r2a_00_evBoxOk 6 ⟨2245, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_113 :
    b6r2a_00_evBoxOk 6 ⟨2249, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_114 :
    b6r2a_00_evBoxOk 6 ⟨2253, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_115 :
    b6r2a_00_evBoxOk 6 ⟨2257, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_116 :
    b6r2a_00_evBoxOk 6 ⟨2261, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_117 :
    b6r2a_00_evBoxOk 6 ⟨2265, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_118 :
    b6r2a_00_evBoxOk 6 ⟨2269, 2277, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_119 :
    b6r2a_00_evBoxOk 6 ⟨2277, 2285, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_120 :
    b6r2a_00_evBoxOk 6 ⟨2285, 2293, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_121 :
    b6r2a_00_evBoxOk 6 ⟨2293, 2301, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_122 :
    b6r2a_00_evBoxOk 6 ⟨2301, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_123 :
    b6r2a_00_evBoxOk 6 ⟨2309, 2317, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_124 :
    b6r2a_00_evBoxOk 6 ⟨2317, 2325, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_125 :
    b6r2a_00_evBoxOk 6 ⟨2325, 2333, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_126 :
    b6r2a_00_evBoxOk 6 ⟨2333, 2341, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_127 :
    b6r2a_00_evBoxOk 6 ⟨2341, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_128 :
    b6r2a_00_evBoxOk 6 ⟨2349, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_129 :
    b6r2a_00_evBoxOk 6 ⟨2357, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_130 :
    b6r2a_00_evBoxOk 6 ⟨2365, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_131 :
    b6r2a_00_evBoxOk 6 ⟨2373, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_132 :
    b6r2a_00_evBoxOk 6 ⟨2381, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_133 :
    b6r2a_00_evBoxOk 6 ⟨2389, 2397, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_134 :
    b6r2a_00_evBoxOk 6 ⟨2397, 2405, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_135 :
    b6r2a_00_evBoxOk 6 ⟨2405, 2413, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_136 :
    b6r2a_00_evBoxOk 6 ⟨2413, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_137 :
    b6r2a_00_evBoxOk 6 ⟨2421, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_138 :
    b6r2a_00_evBoxOk 6 ⟨2429, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_139 :
    b6r2a_00_evBoxOk 6 ⟨2437, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_140 :
    b6r2a_00_evBoxOk 6 ⟨2445, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_141 :
    b6r2a_00_evBoxOk 6 ⟨2453, 2461, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_142 :
    b6r2a_00_evBoxOk 6 ⟨2461, 2469, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_143 :
    b6r2a_00_evBoxOk 6 ⟨2469, 2477, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_144 :
    b6r2a_00_evBoxOk 6 ⟨2477, 2485, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_145 :
    b6r2a_00_evBoxOk 6 ⟨2485, 2493, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_146 :
    b6r2a_00_evBoxOk 6 ⟨2493, 2501, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_147 :
    b6r2a_00_evBoxOk 6 ⟨2501, 2509, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_148 :
    b6r2a_00_evBoxOk 6 ⟨2509, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_149 :
    b6r2a_00_evBoxOk 6 ⟨2517, 2521, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_150 :
    b6r2a_00_evBoxOk 6 ⟨2521, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_151 :
    b6r2a_00_evBoxOk 6 ⟨2525, 2529, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_152 :
    b6r2a_00_evBoxOk 6 ⟨2529, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_153 :
    b6r2a_00_evBoxOk 6 ⟨2533, 2537, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_154 :
    b6r2a_00_evBoxOk 6 ⟨2537, 2541, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_155 :
    b6r2a_00_evBoxOk 6 ⟨2541, 2545, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_156 :
    b6r2a_00_evBoxOk 6 ⟨2545, 2549, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_157 :
    b6r2a_00_evBoxOk 6 ⟨2549, 2553, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_158 :
    b6r2a_00_evBoxOk 6 ⟨2553, 2557, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_159 :
    b6r2a_00_evBoxOk 6 ⟨2557, 2561, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_160 :
    b6r2a_00_evBoxOk 6 ⟨2561, 2565, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_161 :
    b6r2a_00_evBoxOk 6 ⟨2565, 2569, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_162 :
    b6r2a_00_evBoxOk 6 ⟨2569, 2573, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_163 :
    b6r2a_00_evBoxOk 6 ⟨2573, 2577, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_164 :
    b6r2a_00_evBoxOk 6 ⟨2577, 2581, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_165 :
    b6r2a_00_evBoxOk 6 ⟨2581, 2583, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_166 :
    b6r2a_00_evBoxOk 6 ⟨2583, 2585, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_167 :
    b6r2a_00_evBoxOk 6 ⟨2585, 2587, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_168 :
    b6r2a_00_evBoxOk 6 ⟨2587, 2589, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_169 :
    b6r2a_00_evBoxOk 6 ⟨2589, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_170 :
    b6r2a_00_evBoxOk 6 ⟨2591, 2593, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_171 :
    b6r2a_00_evBoxOk 6 ⟨2593, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_172 :
    b6r2a_00_evBoxOk 6 ⟨2595, 2597, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_173 :
    b6r2a_00_evBoxOk 6 ⟨2597, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_174 :
    b6r2a_00_evBoxOk 6 ⟨2599, 2601, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_175 :
    b6r2a_00_evBoxOk 6 ⟨2601, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_176 :
    b6r2a_00_evBoxOk 6 ⟨2603, 2605, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_177 :
    b6r2a_00_evBoxOk 6 ⟨2605, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_178 :
    b6r2a_00_evBoxOk 6 ⟨2607, 2609, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_179 :
    b6r2a_00_evBoxOk 6 ⟨2609, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_180 :
    b6r2a_00_evBoxOk 6 ⟨2611, 2613, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_181 :
    b6r2a_00_evBoxOk 6 ⟨2613, 2615, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_182 :
    b6r2a_00_evBoxOk 6 ⟨2615, 2617, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_183 :
    b6r2a_00_evBoxOk 6 ⟨2617, 2619, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_184 :
    b6r2a_00_evBoxOk 6 ⟨2619, 2621, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_185 :
    b6r2a_00_evBoxOk 6 ⟨2621, 2623, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_186 :
    b6r2a_00_evBoxOk 6 ⟨2623, 2625, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_187 :
    b6r2a_00_evBoxOk 6 ⟨2625, 2627, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_188 :
    b6r2a_00_evBoxOk 6 ⟨2627, 2629, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_189 :
    b6r2a_00_evBoxOk 6 ⟨2629, 2631, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_190 :
    b6r2a_00_evBoxOk 6 ⟨2631, 2633, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_191 :
    b6r2a_00_evBoxOk 6 ⟨2633, 2635, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_192 :
    b6r2a_00_evBoxOk 6 ⟨2635, 2639, 256, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_193 :
    b6r2a_00_evBoxOk 6 ⟨2639, 2643, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_194 :
    b6r2a_00_evBoxOk 6 ⟨2643, 2647, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_195 :
    b6r2a_00_evBoxOk 6 ⟨2647, 2651, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_196 :
    b6r2a_00_evBoxOk 6 ⟨2651, 2655, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_197 :
    b6r2a_00_evBoxOk 6 ⟨2655, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_198 :
    b6r2a_00_evBoxOk 6 ⟨2659, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_199 :
    b6r2a_00_evBoxOk 6 ⟨2663, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_200 :
    b6r2a_00_evBoxOk 6 ⟨2667, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_201 :
    b6r2a_00_evBoxOk 6 ⟨2671, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_202 :
    b6r2a_00_evBoxOk 6 ⟨2675, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_203 :
    b6r2a_00_evBoxOk 6 ⟨2679, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_204 :
    b6r2a_00_evBoxOk 6 ⟨2683, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_205 :
    b6r2a_00_evBoxOk 6 ⟨2687, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_206 :
    b6r2a_00_evBoxOk 6 ⟨2691, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_207 :
    b6r2a_00_evBoxOk 6 ⟨2695, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_208 :
    b6r2a_00_evBoxOk 6 ⟨2699, 2707, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_209 :
    b6r2a_00_evBoxOk 6 ⟨2707, 2715, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_210 :
    b6r2a_00_evBoxOk 6 ⟨2715, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_211 :
    b6r2a_00_evBoxOk 6 ⟨2723, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_212 :
    b6r2a_00_evBoxOk 6 ⟨2731, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_213 :
    b6r2a_00_evBoxOk 6 ⟨2739, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_214 :
    b6r2a_00_evBoxOk 6 ⟨2747, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_215 :
    b6r2a_00_evBoxOk 6 ⟨2755, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_216 :
    b6r2a_00_evBoxOk 6 ⟨2763, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_217 :
    b6r2a_00_evBoxOk 6 ⟨2771, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_218 :
    b6r2a_00_evBoxOk 6 ⟨2779, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_219 :
    b6r2a_00_evBoxOk 6 ⟨2787, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_220 :
    b6r2a_00_evBoxOk 6 ⟨2795, 2803, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_221 :
    b6r2a_00_evBoxOk 6 ⟨2803, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_222 :
    b6r2a_00_evBoxOk 6 ⟨2811, 2819, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_223 :
    b6r2a_00_evBoxOk 6 ⟨2819, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_224 :
    b6r2a_00_evBoxOk 6 ⟨2827, 2835, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_225 :
    b6r2a_00_evBoxOk 6 ⟨2835, 2843, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_226 :
    b6r2a_00_evBoxOk 6 ⟨2843, 2851, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_227 :
    b6r2a_00_evBoxOk 6 ⟨2851, 2859, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_228 :
    b6r2a_00_evBoxOk 6 ⟨2859, 2867, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_229 :
    b6r2a_00_evBoxOk 6 ⟨2867, 2875, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_230 :
    b6r2a_00_evBoxOk 6 ⟨2875, 2883, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_231 :
    b6r2a_00_evBoxOk 6 ⟨2883, 2899, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_232 :
    b6r2a_00_evBoxOk 6 ⟨2899, 2915, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_233 :
    b6r2a_00_evBoxOk 6 ⟨2915, 2931, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_234 :
    b6r2a_00_evBoxOk 6 ⟨2931, 2947, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_235 :
    b6r2a_00_evBoxOk 6 ⟨2947, 2963, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_236 :
    b6r2a_00_evBoxOk 6 ⟨2963, 2979, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_237 :
    b6r2a_00_evBoxOk 6 ⟨2979, 2995, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_238 :
    b6r2a_00_evBoxOk 6 ⟨2995, 3011, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_239 :
    b6r2a_00_evBoxOk 6 ⟨3011, 3027, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_240 :
    b6r2a_00_evBoxOk 6 ⟨3027, 3043, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_241 :
    b6r2a_00_evBoxOk 6 ⟨3043, 3059, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_242 :
    b6r2a_00_evBoxOk 6 ⟨3059, 3075, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_243 :
    b6r2a_00_evBoxOk 6 ⟨3075, 3091, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_244 :
    b6r2a_00_evBoxOk 6 ⟨3091, 3107, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_245 :
    b6r2a_00_evBoxOk 6 ⟨3107, 3123, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_246 :
    b6r2a_00_evBoxOk 6 ⟨3123, 3139, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_247 :
    b6r2a_00_evBoxOk 6 ⟨3139, 3155, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_248 :
    b6r2a_00_evBoxOk 6 ⟨3155, 3171, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_249 :
    b6r2a_00_evBoxOk 6 ⟨3171, 3187, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_250 :
    b6r2a_00_evBoxOk 6 ⟨3187, 3203, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_251 :
    b6r2a_00_evBoxOk 6 ⟨3203, 3219, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_252 :
    b6r2a_00_evBoxOk 6 ⟨3219, 3235, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_253 :
    b6r2a_00_evBoxOk 6 ⟨3235, 3251, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_254 :
    b6r2a_00_evBoxOk 6 ⟨3251, 3267, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_255 :
    b6r2a_00_evBoxOk 6 ⟨3267, 3283, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_256 :
    b6r2a_00_evBoxOk 6 ⟨3283, 3299, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_257 :
    b6r2a_00_evBoxOk 6 ⟨3299, 3315, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_258 :
    b6r2a_00_evBoxOk 6 ⟨3315, 3331, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_259 :
    b6r2a_00_evBoxOk 6 ⟨3331, 3347, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_260 :
    b6r2a_00_evBoxOk 6 ⟨3347, 3363, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_261 :
    b6r2a_00_evBoxOk 6 ⟨3363, 3379, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_262 :
    b6r2a_00_evBoxOk 6 ⟨3379, 3395, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_263 :
    b6r2a_00_evBoxOk 6 ⟨3395, 3427, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_264 :
    b6r2a_00_evBoxOk 6 ⟨3427, 3459, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_265 :
    b6r2a_00_evBoxOk 6 ⟨3459, 3491, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_266 :
    b6r2a_00_evBoxOk 6 ⟨3491, 3523, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_267 :
    b6r2a_00_evBoxOk 6 ⟨3523, 3555, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_268 :
    b6r2a_00_evBoxOk 6 ⟨3555, 3587, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_269 :
    b6r2a_00_evBoxOk 6 ⟨3587, 3619, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_270 :
    b6r2a_00_evBoxOk 6 ⟨3619, 3651, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_271 :
    b6r2a_00_evBoxOk 6 ⟨3651, 3683, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_272 :
    b6r2a_00_evBoxOk 6 ⟨3683, 3715, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_273 :
    b6r2a_00_evBoxOk 6 ⟨3715, 3747, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_274 :
    b6r2a_00_evBoxOk 6 ⟨3747, 3779, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_275 :
    b6r2a_00_evBoxOk 6 ⟨3779, 3811, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_276 :
    b6r2a_00_evBoxOk 6 ⟨3811, 3843, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_277 :
    b6r2a_00_evBoxOk 6 ⟨3843, 3875, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_278 :
    b6r2a_00_evBoxOk 6 ⟨3875, 3907, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_279 :
    b6r2a_00_evBoxOk 6 ⟨3907, 3939, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_280 :
    b6r2a_00_evBoxOk 6 ⟨3939, 3971, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_281 :
    b6r2a_00_evBoxOk 6 ⟨3971, 4003, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_282 :
    b6r2a_00_evBoxOk 6 ⟨4003, 4035, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_283 :
    b6r2a_00_evBoxOk 6 ⟨4035, 4067, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_284 :
    b6r2a_00_evBoxOk 6 ⟨4067, 4131, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_285 :
    b6r2a_00_evBoxOk 6 ⟨4131, 4195, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_286 :
    b6r2a_00_evBoxOk 6 ⟨4195, 4259, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_287 :
    b6r2a_00_evBoxOk 6 ⟨4259, 4323, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_288 :
    b6r2a_00_evBoxOk 6 ⟨4323, 4387, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_289 :
    b6r2a_00_evBoxOk 6 ⟨4387, 4451, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_290 :
    b6r2a_00_evBoxOk 6 ⟨4451, 4515, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_291 :
    b6r2a_00_evBoxOk 6 ⟨4515, 4579, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_292 :
    b6r2a_00_evBoxOk 6 ⟨4579, 4643, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_293 :
    b6r2a_00_evBoxOk 6 ⟨4643, 4707, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_294 :
    b6r2a_00_evBoxOk 6 ⟨4707, 4771, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_295 :
    b6r2a_00_evBoxOk 6 ⟨4771, 4835, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_296 :
    b6r2a_00_evBoxOk 6 ⟨4835, 4899, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_297 :
    b6r2a_00_evBoxOk 6 ⟨4899, 4963, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_298 :
    b6r2a_00_evBoxOk 6 ⟨4963, 5027, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_299 :
    b6r2a_00_evBoxOk 6 ⟨5027, 5091, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_300 :
    b6r2a_00_evBoxOk 6 ⟨5091, 5219, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_301 :
    b6r2a_00_evBoxOk 6 ⟨5219, 5347, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_302 :
    b6r2a_00_evBoxOk 6 ⟨5347, 5475, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_303 :
    b6r2a_00_evBoxOk 6 ⟨5475, 5603, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_304 :
    b6r2a_00_evBoxOk 6 ⟨5603, 5731, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_305 :
    b6r2a_00_evBoxOk 6 ⟨5731, 5859, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_306 :
    b6r2a_00_evBoxOk 6 ⟨5859, 5987, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_307 :
    b6r2a_00_evBoxOk 6 ⟨5987, 6115, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_308 :
    b6r2a_00_evBoxOk 6 ⟨6115, 6243, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_309 :
    b6r2a_00_evBoxOk 6 ⟨6243, 6371, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_310 :
    b6r2a_00_evBoxOk 6 ⟨6371, 6499, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_311 :
    b6r2a_00_evBoxOk 6 ⟨6499, 6627, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_312 :
    b6r2a_00_evBoxOk 6 ⟨6627, 6755, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_313 :
    b6r2a_00_evBoxOk 6 ⟨6755, 6883, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_314 :
    b6r2a_00_evBoxOk 6 ⟨6883, 7011, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_315 :
    b6r2a_00_evBoxOk 6 ⟨7011, 7139, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_316 :
    b6r2a_00_evBoxOk 6 ⟨7139, 7267, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_317 :
    b6r2a_00_evBoxOk 6 ⟨7267, 7523, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_318 :
    b6r2a_00_evBoxOk 6 ⟨7523, 7779, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_319 :
    b6r2a_00_evBoxOk 6 ⟨7779, 8035, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_320 :
    b6r2a_00_evBoxOk 6 ⟨8035, 8291, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_321 :
    b6r2a_00_evBoxOk 6 ⟨8291, 8547, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_322 :
    b6r2a_00_evBoxOk 6 ⟨8547, 8803, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_323 :
    b6r2a_00_evBoxOk 6 ⟨8803, 9059, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_324 :
    b6r2a_00_evBoxOk 6 ⟨9059, 9315, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_325 :
    b6r2a_00_evBoxOk 6 ⟨9315, 9571, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_326 :
    b6r2a_00_evBoxOk 6 ⟨9571, 9827, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_327 :
    b6r2a_00_evBoxOk 6 ⟨9827, 10083, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_328 :
    b6r2a_00_evBoxOk 6 ⟨10083, 10339, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_329 :
    b6r2a_00_evBoxOk 6 ⟨10339, 10595, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_330 :
    b6r2a_00_evBoxOk 6 ⟨10595, 10851, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_331 :
    b6r2a_00_evBoxOk 6 ⟨10851, 11107, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_332 :
    b6r2a_00_evBoxOk 6 ⟨11107, 11363, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_333 :
    b6r2a_00_evBoxOk 6 ⟨11363, 11619, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_334 :
    b6r2a_00_evBoxOk 6 ⟨11619, 11875, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_335 :
    b6r2a_00_evBoxOk 6 ⟨11875, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r2a_00_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      2093 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      7 1 (b6r2a_00_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_59 <|
  hr
private theorem b6r2a_00_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      2285 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      2093 256 (b6r2a_00_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_119 <|
  hr
private theorem b6r2a_00_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      2611 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      2285 256 (b6r2a_00_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_179 <|
  hr
private theorem b6r2a_00_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      3027 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      2611 256 (b6r2a_00_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_239 <|
  hr
private theorem b6r2a_00_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      5091 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      3027 256 (b6r2a_00_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_299 <|
  hr
private theorem b6r2a_00_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      5091 256 b6r2a_00_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_ev6_335 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r2a_00_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_m11 b6r2a_00_m12 b6r2a_00_m22
      b6r2a_00_m11Col b6r2a_00_m12Col b6r2a_00_m22Col
      b6r2a_00_hsI b6r2a_00_hσI b6r2a_00_heI
      6 48 1
      7 1 b6r2a_00_ev6_boxes = true :=
  b6r2a_00_ev6_ok_s0 <|
  b6r2a_00_ev6_ok_s1 <|
  b6r2a_00_ev6_ok_s2 <|
  b6r2a_00_ev6_ok_s3 <|
  b6r2a_00_ev6_ok_s4 <|
  b6r2a_00_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
