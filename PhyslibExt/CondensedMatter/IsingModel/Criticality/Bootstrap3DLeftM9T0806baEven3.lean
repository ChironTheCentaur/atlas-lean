/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806baCore

/-!
# Mixed Even Chunk 3 for `[0.5165,0.51675]x[1.399,1.3995]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t08_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06ba_ev6_0 :
    m9t08_06ba_evBoxOk 6 ⟨1792, 1793, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_1 :
    m9t08_06ba_evBoxOk 6 ⟨1793, 1795, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_2 :
    m9t08_06ba_evBoxOk 6 ⟨1795, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_3 :
    m9t08_06ba_evBoxOk 6 ⟨1797, 1799, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_4 :
    m9t08_06ba_evBoxOk 6 ⟨1799, 1800, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_5 :
    m9t08_06ba_evBoxOk 6 ⟨1800, 1801, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_6 :
    m9t08_06ba_evBoxOk 6 ⟨1801, 1802, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_7 :
    m9t08_06ba_evBoxOk 6 ⟨1802, 1803, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_8 :
    m9t08_06ba_evBoxOk 6 ⟨1803, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_9 :
    m9t08_06ba_evBoxOk 6 ⟨1805, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_10 :
    m9t08_06ba_evBoxOk 6 ⟨1807, 1809, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_11 :
    m9t08_06ba_evBoxOk 6 ⟨1809, 1811, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_12 :
    m9t08_06ba_evBoxOk 6 ⟨1811, 1813, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_13 :
    m9t08_06ba_evBoxOk 6 ⟨1813, 1817, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_14 :
    m9t08_06ba_evBoxOk 6 ⟨1817, 1821, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_15 :
    m9t08_06ba_evBoxOk 6 ⟨1821, 1825, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_16 :
    m9t08_06ba_evBoxOk 6 ⟨1825, 1829, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_17 :
    m9t08_06ba_evBoxOk 6 ⟨1829, 1833, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_18 :
    m9t08_06ba_evBoxOk 6 ⟨1833, 1837, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_19 :
    m9t08_06ba_evBoxOk 6 ⟨1837, 1841, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_20 :
    m9t08_06ba_evBoxOk 6 ⟨1841, 1845, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_21 :
    m9t08_06ba_evBoxOk 6 ⟨1845, 1849, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_22 :
    m9t08_06ba_evBoxOk 6 ⟨1849, 1853, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_23 :
    m9t08_06ba_evBoxOk 6 ⟨1853, 1857, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_24 :
    m9t08_06ba_evBoxOk 6 ⟨1857, 1861, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_25 :
    m9t08_06ba_evBoxOk 6 ⟨1861, 1865, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_26 :
    m9t08_06ba_evBoxOk 6 ⟨1865, 1873, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_27 :
    m9t08_06ba_evBoxOk 6 ⟨1873, 1881, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_28 :
    m9t08_06ba_evBoxOk 6 ⟨1881, 1889, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_29 :
    m9t08_06ba_evBoxOk 6 ⟨1889, 1897, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_30 :
    m9t08_06ba_evBoxOk 6 ⟨1897, 1905, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_31 :
    m9t08_06ba_evBoxOk 6 ⟨1905, 1913, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_32 :
    m9t08_06ba_evBoxOk 6 ⟨1913, 1921, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_33 :
    m9t08_06ba_evBoxOk 6 ⟨1921, 1929, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_34 :
    m9t08_06ba_evBoxOk 6 ⟨1929, 1937, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_35 :
    m9t08_06ba_evBoxOk 6 ⟨1937, 1945, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_36 :
    m9t08_06ba_evBoxOk 6 ⟨1945, 1953, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_37 :
    m9t08_06ba_evBoxOk 6 ⟨1953, 1961, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_38 :
    m9t08_06ba_evBoxOk 6 ⟨1961, 1969, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_39 :
    m9t08_06ba_evBoxOk 6 ⟨1969, 1977, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_40 :
    m9t08_06ba_evBoxOk 6 ⟨1977, 1985, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_41 :
    m9t08_06ba_evBoxOk 6 ⟨1985, 1993, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_42 :
    m9t08_06ba_evBoxOk 6 ⟨1993, 2001, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_43 :
    m9t08_06ba_evBoxOk 6 ⟨2001, 2009, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_44 :
    m9t08_06ba_evBoxOk 6 ⟨2009, 2017, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_45 :
    m9t08_06ba_evBoxOk 6 ⟨2017, 2025, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_46 :
    m9t08_06ba_evBoxOk 6 ⟨2025, 2029, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_47 :
    m9t08_06ba_evBoxOk 6 ⟨2029, 2033, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_48 :
    m9t08_06ba_evBoxOk 6 ⟨2033, 2037, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_49 :
    m9t08_06ba_evBoxOk 6 ⟨2037, 2041, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_50 :
    m9t08_06ba_evBoxOk 6 ⟨2041, 2045, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_51 :
    m9t08_06ba_evBoxOk 6 ⟨2045, 2049, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_52 :
    m9t08_06ba_evBoxOk 6 ⟨2049, 2053, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_53 :
    m9t08_06ba_evBoxOk 6 ⟨2053, 2057, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_54 :
    m9t08_06ba_evBoxOk 6 ⟨2057, 2061, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_55 :
    m9t08_06ba_evBoxOk 6 ⟨2061, 2065, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_56 :
    m9t08_06ba_evBoxOk 6 ⟨2065, 2069, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_57 :
    m9t08_06ba_evBoxOk 6 ⟨2069, 2073, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_58 :
    m9t08_06ba_evBoxOk 6 ⟨2073, 2077, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_59 :
    m9t08_06ba_evBoxOk 6 ⟨2077, 2081, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_60 :
    m9t08_06ba_evBoxOk 6 ⟨2081, 2085, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_61 :
    m9t08_06ba_evBoxOk 6 ⟨2085, 2089, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_62 :
    m9t08_06ba_evBoxOk 6 ⟨2089, 2093, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_63 :
    m9t08_06ba_evBoxOk 6 ⟨2093, 2097, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_64 :
    m9t08_06ba_evBoxOk 6 ⟨2097, 2101, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_65 :
    m9t08_06ba_evBoxOk 6 ⟨2101, 2105, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_66 :
    m9t08_06ba_evBoxOk 6 ⟨2105, 2109, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_67 :
    m9t08_06ba_evBoxOk 6 ⟨2109, 2113, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_68 :
    m9t08_06ba_evBoxOk 6 ⟨2113, 2117, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_69 :
    m9t08_06ba_evBoxOk 6 ⟨2117, 2121, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_70 :
    m9t08_06ba_evBoxOk 6 ⟨2121, 2125, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_71 :
    m9t08_06ba_evBoxOk 6 ⟨2125, 2129, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_72 :
    m9t08_06ba_evBoxOk 6 ⟨2129, 2133, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_73 :
    m9t08_06ba_evBoxOk 6 ⟨2133, 2135, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_74 :
    m9t08_06ba_evBoxOk 6 ⟨2135, 2137, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_75 :
    m9t08_06ba_evBoxOk 6 ⟨2137, 2139, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_76 :
    m9t08_06ba_evBoxOk 6 ⟨2139, 2141, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_77 :
    m9t08_06ba_evBoxOk 6 ⟨2141, 2143, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_78 :
    m9t08_06ba_evBoxOk 6 ⟨2143, 2145, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_79 :
    m9t08_06ba_evBoxOk 6 ⟨2145, 2147, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_80 :
    m9t08_06ba_evBoxOk 6 ⟨2147, 2149, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_81 :
    m9t08_06ba_evBoxOk 6 ⟨2149, 2151, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_82 :
    m9t08_06ba_evBoxOk 6 ⟨2151, 2153, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_83 :
    m9t08_06ba_evBoxOk 6 ⟨2153, 2155, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_84 :
    m9t08_06ba_evBoxOk 6 ⟨2155, 2157, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_85 :
    m9t08_06ba_evBoxOk 6 ⟨2157, 2159, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_86 :
    m9t08_06ba_evBoxOk 6 ⟨2159, 2161, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_87 :
    m9t08_06ba_evBoxOk 6 ⟨2161, 2163, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_88 :
    m9t08_06ba_evBoxOk 6 ⟨2163, 2165, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_89 :
    m9t08_06ba_evBoxOk 6 ⟨2165, 2167, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_90 :
    m9t08_06ba_evBoxOk 6 ⟨2167, 2169, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_91 :
    m9t08_06ba_evBoxOk 6 ⟨2169, 2171, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_92 :
    m9t08_06ba_evBoxOk 6 ⟨2171, 2173, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_93 :
    m9t08_06ba_evBoxOk 6 ⟨2173, 2175, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_94 :
    m9t08_06ba_evBoxOk 6 ⟨2175, 2177, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_95 :
    m9t08_06ba_evBoxOk 6 ⟨2177, 2179, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_96 :
    m9t08_06ba_evBoxOk 6 ⟨2179, 2181, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_97 :
    m9t08_06ba_evBoxOk 6 ⟨2181, 2183, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_98 :
    m9t08_06ba_evBoxOk 6 ⟨2183, 2185, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_99 :
    m9t08_06ba_evBoxOk 6 ⟨2185, 2187, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_100 :
    m9t08_06ba_evBoxOk 6 ⟨2187, 2189, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_101 :
    m9t08_06ba_evBoxOk 6 ⟨2189, 2191, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_102 :
    m9t08_06ba_evBoxOk 6 ⟨2191, 2193, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_103 :
    m9t08_06ba_evBoxOk 6 ⟨2193, 2195, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_104 :
    m9t08_06ba_evBoxOk 6 ⟨2195, 2199, 256, 26, 8, 2⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_105 :
    m9t08_06ba_evBoxOk 6 ⟨2199, 2203, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_106 :
    m9t08_06ba_evBoxOk 6 ⟨2203, 2207, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_107 :
    m9t08_06ba_evBoxOk 6 ⟨2207, 2211, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_108 :
    m9t08_06ba_evBoxOk 6 ⟨2211, 2215, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_109 :
    m9t08_06ba_evBoxOk 6 ⟨2215, 2219, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_110 :
    m9t08_06ba_evBoxOk 6 ⟨2219, 2223, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_111 :
    m9t08_06ba_evBoxOk 6 ⟨2223, 2227, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_112 :
    m9t08_06ba_evBoxOk 6 ⟨2227, 2231, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_113 :
    m9t08_06ba_evBoxOk 6 ⟨2231, 2235, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_114 :
    m9t08_06ba_evBoxOk 6 ⟨2235, 2239, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_115 :
    m9t08_06ba_evBoxOk 6 ⟨2239, 2243, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_116 :
    m9t08_06ba_evBoxOk 6 ⟨2243, 2247, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_117 :
    m9t08_06ba_evBoxOk 6 ⟨2247, 2251, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_118 :
    m9t08_06ba_evBoxOk 6 ⟨2251, 2255, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_119 :
    m9t08_06ba_evBoxOk 6 ⟨2255, 2259, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_120 :
    m9t08_06ba_evBoxOk 6 ⟨2259, 2263, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_121 :
    m9t08_06ba_evBoxOk 6 ⟨2263, 2267, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_122 :
    m9t08_06ba_evBoxOk 6 ⟨2267, 2271, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_123 :
    m9t08_06ba_evBoxOk 6 ⟨2271, 2275, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_124 :
    m9t08_06ba_evBoxOk 6 ⟨2275, 2283, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_125 :
    m9t08_06ba_evBoxOk 6 ⟨2283, 2291, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_126 :
    m9t08_06ba_evBoxOk 6 ⟨2291, 2299, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_127 :
    m9t08_06ba_evBoxOk 6 ⟨2299, 2307, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_128 :
    m9t08_06ba_evBoxOk 6 ⟨2307, 2315, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_129 :
    m9t08_06ba_evBoxOk 6 ⟨2315, 2323, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_130 :
    m9t08_06ba_evBoxOk 6 ⟨2323, 2331, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_131 :
    m9t08_06ba_evBoxOk 6 ⟨2331, 2339, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_132 :
    m9t08_06ba_evBoxOk 6 ⟨2339, 2347, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_133 :
    m9t08_06ba_evBoxOk 6 ⟨2347, 2355, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_134 :
    m9t08_06ba_evBoxOk 6 ⟨2355, 2363, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_135 :
    m9t08_06ba_evBoxOk 6 ⟨2363, 2371, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_136 :
    m9t08_06ba_evBoxOk 6 ⟨2371, 2379, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_137 :
    m9t08_06ba_evBoxOk 6 ⟨2379, 2387, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_138 :
    m9t08_06ba_evBoxOk 6 ⟨2387, 2395, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_139 :
    m9t08_06ba_evBoxOk 6 ⟨2395, 2403, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_140 :
    m9t08_06ba_evBoxOk 6 ⟨2403, 2411, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_141 :
    m9t08_06ba_evBoxOk 6 ⟨2411, 2419, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_142 :
    m9t08_06ba_evBoxOk 6 ⟨2419, 2427, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_143 :
    m9t08_06ba_evBoxOk 6 ⟨2427, 2435, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_144 :
    m9t08_06ba_evBoxOk 6 ⟨2435, 2443, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_145 :
    m9t08_06ba_evBoxOk 6 ⟨2443, 2451, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_146 :
    m9t08_06ba_evBoxOk 6 ⟨2451, 2459, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_147 :
    m9t08_06ba_evBoxOk 6 ⟨2459, 2467, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_148 :
    m9t08_06ba_evBoxOk 6 ⟨2467, 2475, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_149 :
    m9t08_06ba_evBoxOk 6 ⟨2475, 2483, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_150 :
    m9t08_06ba_evBoxOk 6 ⟨2483, 2491, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_151 :
    m9t08_06ba_evBoxOk 6 ⟨2491, 2499, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_152 :
    m9t08_06ba_evBoxOk 6 ⟨2499, 2507, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_153 :
    m9t08_06ba_evBoxOk 6 ⟨2507, 2515, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_154 :
    m9t08_06ba_evBoxOk 6 ⟨2515, 2523, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_155 :
    m9t08_06ba_evBoxOk 6 ⟨2523, 2531, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_156 :
    m9t08_06ba_evBoxOk 6 ⟨2531, 2539, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_157 :
    m9t08_06ba_evBoxOk 6 ⟨2539, 2547, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_158 :
    m9t08_06ba_evBoxOk 6 ⟨2547, 2555, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_159 :
    m9t08_06ba_evBoxOk 6 ⟨2555, 2563, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_160 :
    m9t08_06ba_evBoxOk 6 ⟨2563, 2571, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_161 :
    m9t08_06ba_evBoxOk 6 ⟨2571, 2579, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_162 :
    m9t08_06ba_evBoxOk 6 ⟨2579, 2587, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_163 :
    m9t08_06ba_evBoxOk 6 ⟨2587, 2595, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_164 :
    m9t08_06ba_evBoxOk 6 ⟨2595, 2603, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_165 :
    m9t08_06ba_evBoxOk 6 ⟨2603, 2611, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_166 :
    m9t08_06ba_evBoxOk 6 ⟨2611, 2619, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_167 :
    m9t08_06ba_evBoxOk 6 ⟨2619, 2627, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_168 :
    m9t08_06ba_evBoxOk 6 ⟨2627, 2631, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_169 :
    m9t08_06ba_evBoxOk 6 ⟨2631, 2635, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_170 :
    m9t08_06ba_evBoxOk 6 ⟨2635, 2639, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_171 :
    m9t08_06ba_evBoxOk 6 ⟨2639, 2643, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_172 :
    m9t08_06ba_evBoxOk 6 ⟨2643, 2647, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_173 :
    m9t08_06ba_evBoxOk 6 ⟨2647, 2651, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_174 :
    m9t08_06ba_evBoxOk 6 ⟨2651, 2655, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_175 :
    m9t08_06ba_evBoxOk 6 ⟨2655, 2659, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_176 :
    m9t08_06ba_evBoxOk 6 ⟨2659, 2663, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_177 :
    m9t08_06ba_evBoxOk 6 ⟨2663, 2667, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_178 :
    m9t08_06ba_evBoxOk 6 ⟨2667, 2671, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_179 :
    m9t08_06ba_evBoxOk 6 ⟨2671, 2675, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_180 :
    m9t08_06ba_evBoxOk 6 ⟨2675, 2679, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_181 :
    m9t08_06ba_evBoxOk 6 ⟨2679, 2683, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_182 :
    m9t08_06ba_evBoxOk 6 ⟨2683, 2687, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_183 :
    m9t08_06ba_evBoxOk 6 ⟨2687, 2691, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_184 :
    m9t08_06ba_evBoxOk 6 ⟨2691, 2695, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_185 :
    m9t08_06ba_evBoxOk 6 ⟨2695, 2699, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_186 :
    m9t08_06ba_evBoxOk 6 ⟨2699, 2703, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_187 :
    m9t08_06ba_evBoxOk 6 ⟨2703, 2707, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_188 :
    m9t08_06ba_evBoxOk 6 ⟨2707, 2711, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_189 :
    m9t08_06ba_evBoxOk 6 ⟨2711, 2715, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_190 :
    m9t08_06ba_evBoxOk 6 ⟨2715, 2719, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_191 :
    m9t08_06ba_evBoxOk 6 ⟨2719, 2723, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_192 :
    m9t08_06ba_evBoxOk 6 ⟨2723, 2727, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_193 :
    m9t08_06ba_evBoxOk 6 ⟨2727, 2731, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_194 :
    m9t08_06ba_evBoxOk 6 ⟨2731, 2735, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_195 :
    m9t08_06ba_evBoxOk 6 ⟨2735, 2739, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_196 :
    m9t08_06ba_evBoxOk 6 ⟨2739, 2743, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_197 :
    m9t08_06ba_evBoxOk 6 ⟨2743, 2747, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_198 :
    m9t08_06ba_evBoxOk 6 ⟨2747, 2751, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_199 :
    m9t08_06ba_evBoxOk 6 ⟨2751, 2755, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_200 :
    m9t08_06ba_evBoxOk 6 ⟨2755, 2759, 256, 25, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_201 :
    m9t08_06ba_evBoxOk 6 ⟨2759, 2761, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_202 :
    m9t08_06ba_evBoxOk 6 ⟨2761, 2763, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_203 :
    m9t08_06ba_evBoxOk 6 ⟨2763, 2765, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_204 :
    m9t08_06ba_evBoxOk 6 ⟨2765, 2767, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_205 :
    m9t08_06ba_evBoxOk 6 ⟨2767, 2769, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_206 :
    m9t08_06ba_evBoxOk 6 ⟨2769, 2773, 256, 25, 9, 2⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_207 :
    m9t08_06ba_evBoxOk 6 ⟨2773, 2777, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_208 :
    m9t08_06ba_evBoxOk 6 ⟨2777, 2781, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_209 :
    m9t08_06ba_evBoxOk 6 ⟨2781, 2785, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_210 :
    m9t08_06ba_evBoxOk 6 ⟨2785, 2789, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_211 :
    m9t08_06ba_evBoxOk 6 ⟨2789, 2793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_212 :
    m9t08_06ba_evBoxOk 6 ⟨2793, 2797, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_213 :
    m9t08_06ba_evBoxOk 6 ⟨2797, 2801, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_214 :
    m9t08_06ba_evBoxOk 6 ⟨2801, 2805, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_215 :
    m9t08_06ba_evBoxOk 6 ⟨2805, 2809, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_216 :
    m9t08_06ba_evBoxOk 6 ⟨2809, 2813, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_217 :
    m9t08_06ba_evBoxOk 6 ⟨2813, 2817, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_218 :
    m9t08_06ba_evBoxOk 6 ⟨2817, 2821, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_219 :
    m9t08_06ba_evBoxOk 6 ⟨2821, 2825, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_220 :
    m9t08_06ba_evBoxOk 6 ⟨2825, 2829, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_221 :
    m9t08_06ba_evBoxOk 6 ⟨2829, 2833, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_222 :
    m9t08_06ba_evBoxOk 6 ⟨2833, 2837, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_223 :
    m9t08_06ba_evBoxOk 6 ⟨2837, 2841, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_224 :
    m9t08_06ba_evBoxOk 6 ⟨2841, 2845, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_225 :
    m9t08_06ba_evBoxOk 6 ⟨2845, 2849, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_226 :
    m9t08_06ba_evBoxOk 6 ⟨2849, 2853, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_227 :
    m9t08_06ba_evBoxOk 6 ⟨2853, 2857, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_228 :
    m9t08_06ba_evBoxOk 6 ⟨2857, 2861, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_229 :
    m9t08_06ba_evBoxOk 6 ⟨2861, 2865, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_230 :
    m9t08_06ba_evBoxOk 6 ⟨2865, 2869, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_231 :
    m9t08_06ba_evBoxOk 6 ⟨2869, 2873, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_232 :
    m9t08_06ba_evBoxOk 6 ⟨2873, 2877, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_233 :
    m9t08_06ba_evBoxOk 6 ⟨2877, 2881, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_234 :
    m9t08_06ba_evBoxOk 6 ⟨2881, 2885, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_235 :
    m9t08_06ba_evBoxOk 6 ⟨2885, 2889, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_236 :
    m9t08_06ba_evBoxOk 6 ⟨2889, 2893, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_237 :
    m9t08_06ba_evBoxOk 6 ⟨2893, 2897, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_238 :
    m9t08_06ba_evBoxOk 6 ⟨2897, 2905, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_239 :
    m9t08_06ba_evBoxOk 6 ⟨2905, 2913, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_240 :
    m9t08_06ba_evBoxOk 6 ⟨2913, 2921, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_241 :
    m9t08_06ba_evBoxOk 6 ⟨2921, 2929, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_242 :
    m9t08_06ba_evBoxOk 6 ⟨2929, 2937, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_243 :
    m9t08_06ba_evBoxOk 6 ⟨2937, 2945, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_244 :
    m9t08_06ba_evBoxOk 6 ⟨2945, 2953, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_245 :
    m9t08_06ba_evBoxOk 6 ⟨2953, 2961, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_246 :
    m9t08_06ba_evBoxOk 6 ⟨2961, 2969, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_247 :
    m9t08_06ba_evBoxOk 6 ⟨2969, 2977, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_248 :
    m9t08_06ba_evBoxOk 6 ⟨2977, 2985, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_249 :
    m9t08_06ba_evBoxOk 6 ⟨2985, 2993, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_250 :
    m9t08_06ba_evBoxOk 6 ⟨2993, 3001, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_251 :
    m9t08_06ba_evBoxOk 6 ⟨3001, 3009, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_252 :
    m9t08_06ba_evBoxOk 6 ⟨3009, 3017, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_253 :
    m9t08_06ba_evBoxOk 6 ⟨3017, 3025, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_254 :
    m9t08_06ba_evBoxOk 6 ⟨3025, 3033, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_255 :
    m9t08_06ba_evBoxOk 6 ⟨3033, 3041, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_256 :
    m9t08_06ba_evBoxOk 6 ⟨3041, 3049, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_257 :
    m9t08_06ba_evBoxOk 6 ⟨3049, 3057, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_258 :
    m9t08_06ba_evBoxOk 6 ⟨3057, 3065, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_259 :
    m9t08_06ba_evBoxOk 6 ⟨3065, 3073, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_260 :
    m9t08_06ba_evBoxOk 6 ⟨3073, 3081, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_261 :
    m9t08_06ba_evBoxOk 6 ⟨3081, 3089, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_262 :
    m9t08_06ba_evBoxOk 6 ⟨3089, 3097, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_263 :
    m9t08_06ba_evBoxOk 6 ⟨3097, 3105, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_264 :
    m9t08_06ba_evBoxOk 6 ⟨3105, 3113, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_265 :
    m9t08_06ba_evBoxOk 6 ⟨3113, 3121, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_266 :
    m9t08_06ba_evBoxOk 6 ⟨3121, 3129, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_267 :
    m9t08_06ba_evBoxOk 6 ⟨3129, 3145, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_268 :
    m9t08_06ba_evBoxOk 6 ⟨3145, 3161, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_269 :
    m9t08_06ba_evBoxOk 6 ⟨3161, 3177, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_270 :
    m9t08_06ba_evBoxOk 6 ⟨3177, 3193, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_271 :
    m9t08_06ba_evBoxOk 6 ⟨3193, 3209, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_272 :
    m9t08_06ba_evBoxOk 6 ⟨3209, 3225, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_273 :
    m9t08_06ba_evBoxOk 6 ⟨3225, 3241, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_274 :
    m9t08_06ba_evBoxOk 6 ⟨3241, 3257, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_275 :
    m9t08_06ba_evBoxOk 6 ⟨3257, 3273, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_276 :
    m9t08_06ba_evBoxOk 6 ⟨3273, 3289, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_277 :
    m9t08_06ba_evBoxOk 6 ⟨3289, 3305, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_278 :
    m9t08_06ba_evBoxOk 6 ⟨3305, 3321, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_279 :
    m9t08_06ba_evBoxOk 6 ⟨3321, 3337, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_280 :
    m9t08_06ba_evBoxOk 6 ⟨3337, 3353, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_281 :
    m9t08_06ba_evBoxOk 6 ⟨3353, 3369, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_282 :
    m9t08_06ba_evBoxOk 6 ⟨3369, 3385, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_283 :
    m9t08_06ba_evBoxOk 6 ⟨3385, 3401, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_284 :
    m9t08_06ba_evBoxOk 6 ⟨3401, 3417, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_285 :
    m9t08_06ba_evBoxOk 6 ⟨3417, 3433, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_286 :
    m9t08_06ba_evBoxOk 6 ⟨3433, 3449, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_287 :
    m9t08_06ba_evBoxOk 6 ⟨3449, 3465, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_288 :
    m9t08_06ba_evBoxOk 6 ⟨3465, 3481, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_289 :
    m9t08_06ba_evBoxOk 6 ⟨3481, 3497, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_290 :
    m9t08_06ba_evBoxOk 6 ⟨3497, 3529, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_291 :
    m9t08_06ba_evBoxOk 6 ⟨3529, 3561, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_292 :
    m9t08_06ba_evBoxOk 6 ⟨3561, 3593, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_293 :
    m9t08_06ba_evBoxOk 6 ⟨3593, 3625, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_294 :
    m9t08_06ba_evBoxOk 6 ⟨3625, 3657, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_295 :
    m9t08_06ba_evBoxOk 6 ⟨3657, 3689, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_296 :
    m9t08_06ba_evBoxOk 6 ⟨3689, 3721, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_297 :
    m9t08_06ba_evBoxOk 6 ⟨3721, 3753, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_298 :
    m9t08_06ba_evBoxOk 6 ⟨3753, 3785, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_299 :
    m9t08_06ba_evBoxOk 6 ⟨3785, 3817, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_300 :
    m9t08_06ba_evBoxOk 6 ⟨3817, 3849, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_301 :
    m9t08_06ba_evBoxOk 6 ⟨3849, 3881, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_302 :
    m9t08_06ba_evBoxOk 6 ⟨3881, 3913, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_303 :
    m9t08_06ba_evBoxOk 6 ⟨3913, 3945, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_304 :
    m9t08_06ba_evBoxOk 6 ⟨3945, 3977, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_305 :
    m9t08_06ba_evBoxOk 6 ⟨3977, 4009, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_306 :
    m9t08_06ba_evBoxOk 6 ⟨4009, 4041, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_307 :
    m9t08_06ba_evBoxOk 6 ⟨4041, 4073, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_308 :
    m9t08_06ba_evBoxOk 6 ⟨4073, 4137, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_309 :
    m9t08_06ba_evBoxOk 6 ⟨4137, 4201, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_310 :
    m9t08_06ba_evBoxOk 6 ⟨4201, 4265, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_311 :
    m9t08_06ba_evBoxOk 6 ⟨4265, 4329, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_312 :
    m9t08_06ba_evBoxOk 6 ⟨4329, 4393, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_313 :
    m9t08_06ba_evBoxOk 6 ⟨4393, 4457, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_314 :
    m9t08_06ba_evBoxOk 6 ⟨4457, 4521, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_315 :
    m9t08_06ba_evBoxOk 6 ⟨4521, 4585, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_316 :
    m9t08_06ba_evBoxOk 6 ⟨4585, 4649, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_317 :
    m9t08_06ba_evBoxOk 6 ⟨4649, 4713, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_318 :
    m9t08_06ba_evBoxOk 6 ⟨4713, 4777, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_319 :
    m9t08_06ba_evBoxOk 6 ⟨4777, 4841, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_320 :
    m9t08_06ba_evBoxOk 6 ⟨4841, 4905, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_321 :
    m9t08_06ba_evBoxOk 6 ⟨4905, 4969, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_322 :
    m9t08_06ba_evBoxOk 6 ⟨4969, 5033, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_323 :
    m9t08_06ba_evBoxOk 6 ⟨5033, 5161, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_324 :
    m9t08_06ba_evBoxOk 6 ⟨5161, 5289, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_325 :
    m9t08_06ba_evBoxOk 6 ⟨5289, 5417, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_326 :
    m9t08_06ba_evBoxOk 6 ⟨5417, 5545, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_327 :
    m9t08_06ba_evBoxOk 6 ⟨5545, 5673, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_328 :
    m9t08_06ba_evBoxOk 6 ⟨5673, 5801, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_329 :
    m9t08_06ba_evBoxOk 6 ⟨5801, 5929, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_330 :
    m9t08_06ba_evBoxOk 6 ⟨5929, 6057, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_331 :
    m9t08_06ba_evBoxOk 6 ⟨6057, 6185, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_332 :
    m9t08_06ba_evBoxOk 6 ⟨6185, 6313, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_333 :
    m9t08_06ba_evBoxOk 6 ⟨6313, 6441, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_334 :
    m9t08_06ba_evBoxOk 6 ⟨6441, 6569, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_335 :
    m9t08_06ba_evBoxOk 6 ⟨6569, 6697, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_336 :
    m9t08_06ba_evBoxOk 6 ⟨6697, 6953, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_337 :
    m9t08_06ba_evBoxOk 6 ⟨6953, 7209, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_338 :
    m9t08_06ba_evBoxOk 6 ⟨7209, 7465, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_339 :
    m9t08_06ba_evBoxOk 6 ⟨7465, 7721, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_340 :
    m9t08_06ba_evBoxOk 6 ⟨7721, 7977, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_341 :
    m9t08_06ba_evBoxOk 6 ⟨7977, 8233, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_342 :
    m9t08_06ba_evBoxOk 6 ⟨8233, 8489, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_343 :
    m9t08_06ba_evBoxOk 6 ⟨8489, 8745, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_344 :
    m9t08_06ba_evBoxOk 6 ⟨8745, 9001, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_345 :
    m9t08_06ba_evBoxOk 6 ⟨9001, 9257, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_346 :
    m9t08_06ba_evBoxOk 6 ⟨9257, 9513, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_347 :
    m9t08_06ba_evBoxOk 6 ⟨9513, 9769, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_348 :
    m9t08_06ba_evBoxOk 6 ⟨9769, 10025, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_349 :
    m9t08_06ba_evBoxOk 6 ⟨10025, 10281, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_350 :
    m9t08_06ba_evBoxOk 6 ⟨10281, 10537, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_351 :
    m9t08_06ba_evBoxOk 6 ⟨10537, 10793, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_352 :
    m9t08_06ba_evBoxOk 6 ⟨10793, 11049, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_353 :
    m9t08_06ba_evBoxOk 6 ⟨11049, 11561, 256, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_354 :
    m9t08_06ba_evBoxOk 6 ⟨11561, 12073, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_355 :
    m9t08_06ba_evBoxOk 6 ⟨12073, 12585, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_356 :
    m9t08_06ba_evBoxOk 6 ⟨12585, 13097, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_357 :
    m9t08_06ba_evBoxOk 6 ⟨13097, 13609, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_358 :
    m9t08_06ba_evBoxOk 6 ⟨13609, 14121, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_359 :
    m9t08_06ba_evBoxOk 6 ⟨14121, 14633, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_360 :
    m9t08_06ba_evBoxOk 6 ⟨29266, 29993, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_361 :
    m9t08_06ba_evBoxOk 6 ⟨29993, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      2081 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      7 1 (m9t08_06ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_59 <|
  hr
private theorem m9t08_06ba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      2259 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      2081 256 (m9t08_06ba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_119 <|
  hr
private theorem m9t08_06ba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      2675 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      2259 256 (m9t08_06ba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_179 <|
  hr
private theorem m9t08_06ba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      2913 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      2675 256 (m9t08_06ba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_239 <|
  hr
private theorem m9t08_06ba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      3817 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      2913 256 (m9t08_06ba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_299 <|
  hr
private theorem m9t08_06ba_ev6_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      14633 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      3817 256 (m9t08_06ba_ev6_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_359 <|
  hr
private theorem m9t08_06ba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      14633 256 m9t08_06ba_ev6_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_ev6_361 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t08_06ba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_m11 m9t08_06ba_m12 m9t08_06ba_m22
      m9t08_06ba_m11Col m9t08_06ba_m12Col m9t08_06ba_m22Col
      m9t08_06ba_hsI m9t08_06ba_hσI m9t08_06ba_heI
      6 60 1
      7 1 m9t08_06ba_ev6_boxes = true :=
  m9t08_06ba_ev6_ok_s0 <|
  m9t08_06ba_ev6_ok_s1 <|
  m9t08_06ba_ev6_ok_s2 <|
  m9t08_06ba_ev6_ok_s3 <|
  m9t08_06ba_ev6_ok_s4 <|
  m9t08_06ba_ev6_ok_s5 <|
  m9t08_06ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
