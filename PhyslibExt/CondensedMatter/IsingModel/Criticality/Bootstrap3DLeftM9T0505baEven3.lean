/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0505baCore

/-!
# Mixed Even Chunk 3 for `[0.5165,0.51675]x[1.3925,1.393]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t05_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_05ba_ev6_0 :
    m9t05_05ba_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_1 :
    m9t05_05ba_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_2 :
    m9t05_05ba_evBoxOk 6 ⟨897, 898, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_3 :
    m9t05_05ba_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_4 :
    m9t05_05ba_evBoxOk 6 ⟨1797, 1798, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_5 :
    m9t05_05ba_evBoxOk 6 ⟨1798, 1799, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_6 :
    m9t05_05ba_evBoxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_7 :
    m9t05_05ba_evBoxOk 6 ⟨1800, 1801, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_8 :
    m9t05_05ba_evBoxOk 6 ⟨1801, 1802, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_9 :
    m9t05_05ba_evBoxOk 6 ⟨1802, 1803, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_10 :
    m9t05_05ba_evBoxOk 6 ⟨1803, 1804, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_11 :
    m9t05_05ba_evBoxOk 6 ⟨1804, 1805, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_12 :
    m9t05_05ba_evBoxOk 6 ⟨1805, 1807, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_13 :
    m9t05_05ba_evBoxOk 6 ⟨1807, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_14 :
    m9t05_05ba_evBoxOk 6 ⟨1809, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_15 :
    m9t05_05ba_evBoxOk 6 ⟨1811, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_16 :
    m9t05_05ba_evBoxOk 6 ⟨1813, 1815, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_17 :
    m9t05_05ba_evBoxOk 6 ⟨1815, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_18 :
    m9t05_05ba_evBoxOk 6 ⟨1817, 1821, 256, 21, 9, 2⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_19 :
    m9t05_05ba_evBoxOk 6 ⟨1821, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_20 :
    m9t05_05ba_evBoxOk 6 ⟨1825, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_21 :
    m9t05_05ba_evBoxOk 6 ⟨1829, 1833, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_22 :
    m9t05_05ba_evBoxOk 6 ⟨1833, 1837, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_23 :
    m9t05_05ba_evBoxOk 6 ⟨1837, 1841, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_24 :
    m9t05_05ba_evBoxOk 6 ⟨1841, 1845, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_25 :
    m9t05_05ba_evBoxOk 6 ⟨1845, 1849, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_26 :
    m9t05_05ba_evBoxOk 6 ⟨1849, 1853, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_27 :
    m9t05_05ba_evBoxOk 6 ⟨1853, 1857, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_28 :
    m9t05_05ba_evBoxOk 6 ⟨1857, 1861, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_29 :
    m9t05_05ba_evBoxOk 6 ⟨1861, 1865, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_30 :
    m9t05_05ba_evBoxOk 6 ⟨1865, 1873, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_31 :
    m9t05_05ba_evBoxOk 6 ⟨1873, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_32 :
    m9t05_05ba_evBoxOk 6 ⟨1881, 1889, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_33 :
    m9t05_05ba_evBoxOk 6 ⟨1889, 1897, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_34 :
    m9t05_05ba_evBoxOk 6 ⟨1897, 1905, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_35 :
    m9t05_05ba_evBoxOk 6 ⟨1905, 1913, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_36 :
    m9t05_05ba_evBoxOk 6 ⟨1913, 1921, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_37 :
    m9t05_05ba_evBoxOk 6 ⟨1921, 1929, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_38 :
    m9t05_05ba_evBoxOk 6 ⟨1929, 1937, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_39 :
    m9t05_05ba_evBoxOk 6 ⟨1937, 1945, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_40 :
    m9t05_05ba_evBoxOk 6 ⟨1945, 1953, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_41 :
    m9t05_05ba_evBoxOk 6 ⟨1953, 1961, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_42 :
    m9t05_05ba_evBoxOk 6 ⟨1961, 1969, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_43 :
    m9t05_05ba_evBoxOk 6 ⟨1969, 1977, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_44 :
    m9t05_05ba_evBoxOk 6 ⟨1977, 1985, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_45 :
    m9t05_05ba_evBoxOk 6 ⟨1985, 1993, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_46 :
    m9t05_05ba_evBoxOk 6 ⟨1993, 2001, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_47 :
    m9t05_05ba_evBoxOk 6 ⟨2001, 2009, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_48 :
    m9t05_05ba_evBoxOk 6 ⟨2009, 2017, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_49 :
    m9t05_05ba_evBoxOk 6 ⟨2017, 2025, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_50 :
    m9t05_05ba_evBoxOk 6 ⟨2025, 2033, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_51 :
    m9t05_05ba_evBoxOk 6 ⟨2033, 2041, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_52 :
    m9t05_05ba_evBoxOk 6 ⟨2041, 2049, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_53 :
    m9t05_05ba_evBoxOk 6 ⟨2049, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_54 :
    m9t05_05ba_evBoxOk 6 ⟨2057, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_55 :
    m9t05_05ba_evBoxOk 6 ⟨2065, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_56 :
    m9t05_05ba_evBoxOk 6 ⟨2073, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_57 :
    m9t05_05ba_evBoxOk 6 ⟨2081, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_58 :
    m9t05_05ba_evBoxOk 6 ⟨2089, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_59 :
    m9t05_05ba_evBoxOk 6 ⟨2097, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_60 :
    m9t05_05ba_evBoxOk 6 ⟨2105, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_61 :
    m9t05_05ba_evBoxOk 6 ⟨2113, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_62 :
    m9t05_05ba_evBoxOk 6 ⟨2121, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_63 :
    m9t05_05ba_evBoxOk 6 ⟨2129, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_64 :
    m9t05_05ba_evBoxOk 6 ⟨2137, 2145, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_65 :
    m9t05_05ba_evBoxOk 6 ⟨2145, 2153, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_66 :
    m9t05_05ba_evBoxOk 6 ⟨2153, 2161, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_67 :
    m9t05_05ba_evBoxOk 6 ⟨2161, 2165, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_68 :
    m9t05_05ba_evBoxOk 6 ⟨2165, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_69 :
    m9t05_05ba_evBoxOk 6 ⟨2169, 2173, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_70 :
    m9t05_05ba_evBoxOk 6 ⟨2173, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_71 :
    m9t05_05ba_evBoxOk 6 ⟨2177, 2181, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_72 :
    m9t05_05ba_evBoxOk 6 ⟨2181, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_73 :
    m9t05_05ba_evBoxOk 6 ⟨2185, 2189, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_74 :
    m9t05_05ba_evBoxOk 6 ⟨2189, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_75 :
    m9t05_05ba_evBoxOk 6 ⟨2193, 2197, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_76 :
    m9t05_05ba_evBoxOk 6 ⟨2197, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_77 :
    m9t05_05ba_evBoxOk 6 ⟨2201, 2205, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_78 :
    m9t05_05ba_evBoxOk 6 ⟨2205, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_79 :
    m9t05_05ba_evBoxOk 6 ⟨2209, 2213, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_80 :
    m9t05_05ba_evBoxOk 6 ⟨2213, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_81 :
    m9t05_05ba_evBoxOk 6 ⟨2217, 2221, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_82 :
    m9t05_05ba_evBoxOk 6 ⟨2221, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_83 :
    m9t05_05ba_evBoxOk 6 ⟨2225, 2229, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_84 :
    m9t05_05ba_evBoxOk 6 ⟨2229, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_85 :
    m9t05_05ba_evBoxOk 6 ⟨2233, 2237, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_86 :
    m9t05_05ba_evBoxOk 6 ⟨2237, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_87 :
    m9t05_05ba_evBoxOk 6 ⟨2241, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_88 :
    m9t05_05ba_evBoxOk 6 ⟨2245, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_89 :
    m9t05_05ba_evBoxOk 6 ⟨2249, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_90 :
    m9t05_05ba_evBoxOk 6 ⟨2253, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_91 :
    m9t05_05ba_evBoxOk 6 ⟨2257, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_92 :
    m9t05_05ba_evBoxOk 6 ⟨2261, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_93 :
    m9t05_05ba_evBoxOk 6 ⟨2265, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_94 :
    m9t05_05ba_evBoxOk 6 ⟨2269, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_95 :
    m9t05_05ba_evBoxOk 6 ⟨2273, 2277, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_96 :
    m9t05_05ba_evBoxOk 6 ⟨2277, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_97 :
    m9t05_05ba_evBoxOk 6 ⟨2281, 2285, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_98 :
    m9t05_05ba_evBoxOk 6 ⟨2285, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_99 :
    m9t05_05ba_evBoxOk 6 ⟨2289, 2293, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_100 :
    m9t05_05ba_evBoxOk 6 ⟨2293, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_101 :
    m9t05_05ba_evBoxOk 6 ⟨2297, 2301, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_102 :
    m9t05_05ba_evBoxOk 6 ⟨2301, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_103 :
    m9t05_05ba_evBoxOk 6 ⟨2305, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_104 :
    m9t05_05ba_evBoxOk 6 ⟨2309, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_105 :
    m9t05_05ba_evBoxOk 6 ⟨2313, 2317, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_106 :
    m9t05_05ba_evBoxOk 6 ⟨2317, 2325, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_107 :
    m9t05_05ba_evBoxOk 6 ⟨2325, 2333, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_108 :
    m9t05_05ba_evBoxOk 6 ⟨2333, 2341, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_109 :
    m9t05_05ba_evBoxOk 6 ⟨2341, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_110 :
    m9t05_05ba_evBoxOk 6 ⟨2349, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_111 :
    m9t05_05ba_evBoxOk 6 ⟨2357, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_112 :
    m9t05_05ba_evBoxOk 6 ⟨2365, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_113 :
    m9t05_05ba_evBoxOk 6 ⟨2373, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_114 :
    m9t05_05ba_evBoxOk 6 ⟨2381, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_115 :
    m9t05_05ba_evBoxOk 6 ⟨2389, 2397, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_116 :
    m9t05_05ba_evBoxOk 6 ⟨2397, 2405, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_117 :
    m9t05_05ba_evBoxOk 6 ⟨2405, 2413, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_118 :
    m9t05_05ba_evBoxOk 6 ⟨2413, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_119 :
    m9t05_05ba_evBoxOk 6 ⟨2421, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_120 :
    m9t05_05ba_evBoxOk 6 ⟨2429, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_121 :
    m9t05_05ba_evBoxOk 6 ⟨2437, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_122 :
    m9t05_05ba_evBoxOk 6 ⟨2445, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_123 :
    m9t05_05ba_evBoxOk 6 ⟨2453, 2461, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_124 :
    m9t05_05ba_evBoxOk 6 ⟨2461, 2469, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_125 :
    m9t05_05ba_evBoxOk 6 ⟨2469, 2477, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_126 :
    m9t05_05ba_evBoxOk 6 ⟨2477, 2485, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_127 :
    m9t05_05ba_evBoxOk 6 ⟨2485, 2493, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_128 :
    m9t05_05ba_evBoxOk 6 ⟨2493, 2501, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_129 :
    m9t05_05ba_evBoxOk 6 ⟨2501, 2509, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_130 :
    m9t05_05ba_evBoxOk 6 ⟨2509, 2517, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_131 :
    m9t05_05ba_evBoxOk 6 ⟨2517, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_132 :
    m9t05_05ba_evBoxOk 6 ⟨2525, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_133 :
    m9t05_05ba_evBoxOk 6 ⟨2533, 2541, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_134 :
    m9t05_05ba_evBoxOk 6 ⟨2541, 2549, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_135 :
    m9t05_05ba_evBoxOk 6 ⟨2549, 2557, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_136 :
    m9t05_05ba_evBoxOk 6 ⟨2557, 2565, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_137 :
    m9t05_05ba_evBoxOk 6 ⟨2565, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_138 :
    m9t05_05ba_evBoxOk 6 ⟨2573, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_139 :
    m9t05_05ba_evBoxOk 6 ⟨2581, 2589, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_140 :
    m9t05_05ba_evBoxOk 6 ⟨2589, 2597, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_141 :
    m9t05_05ba_evBoxOk 6 ⟨2597, 2605, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_142 :
    m9t05_05ba_evBoxOk 6 ⟨2605, 2613, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_143 :
    m9t05_05ba_evBoxOk 6 ⟨2613, 2621, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_144 :
    m9t05_05ba_evBoxOk 6 ⟨2621, 2625, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_145 :
    m9t05_05ba_evBoxOk 6 ⟨2625, 2629, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_146 :
    m9t05_05ba_evBoxOk 6 ⟨2629, 2633, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_147 :
    m9t05_05ba_evBoxOk 6 ⟨2633, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_148 :
    m9t05_05ba_evBoxOk 6 ⟨2637, 2641, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_149 :
    m9t05_05ba_evBoxOk 6 ⟨2641, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_150 :
    m9t05_05ba_evBoxOk 6 ⟨2645, 2649, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_151 :
    m9t05_05ba_evBoxOk 6 ⟨2649, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_152 :
    m9t05_05ba_evBoxOk 6 ⟨2653, 2657, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_153 :
    m9t05_05ba_evBoxOk 6 ⟨2657, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_154 :
    m9t05_05ba_evBoxOk 6 ⟨2661, 2665, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_155 :
    m9t05_05ba_evBoxOk 6 ⟨2665, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_156 :
    m9t05_05ba_evBoxOk 6 ⟨2669, 2673, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_157 :
    m9t05_05ba_evBoxOk 6 ⟨2673, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_158 :
    m9t05_05ba_evBoxOk 6 ⟨2677, 2681, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_159 :
    m9t05_05ba_evBoxOk 6 ⟨2681, 2685, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_160 :
    m9t05_05ba_evBoxOk 6 ⟨2685, 2689, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_161 :
    m9t05_05ba_evBoxOk 6 ⟨2689, 2693, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_162 :
    m9t05_05ba_evBoxOk 6 ⟨2693, 2697, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_163 :
    m9t05_05ba_evBoxOk 6 ⟨2697, 2701, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_164 :
    m9t05_05ba_evBoxOk 6 ⟨2701, 2705, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_165 :
    m9t05_05ba_evBoxOk 6 ⟨2705, 2709, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_166 :
    m9t05_05ba_evBoxOk 6 ⟨2709, 2713, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_167 :
    m9t05_05ba_evBoxOk 6 ⟨2713, 2717, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_168 :
    m9t05_05ba_evBoxOk 6 ⟨2717, 2721, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_169 :
    m9t05_05ba_evBoxOk 6 ⟨2721, 2725, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_170 :
    m9t05_05ba_evBoxOk 6 ⟨2725, 2729, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_171 :
    m9t05_05ba_evBoxOk 6 ⟨2729, 2733, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_172 :
    m9t05_05ba_evBoxOk 6 ⟨2733, 2737, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_173 :
    m9t05_05ba_evBoxOk 6 ⟨2737, 2741, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_174 :
    m9t05_05ba_evBoxOk 6 ⟨2741, 2745, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_175 :
    m9t05_05ba_evBoxOk 6 ⟨2745, 2749, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_176 :
    m9t05_05ba_evBoxOk 6 ⟨2749, 2753, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_177 :
    m9t05_05ba_evBoxOk 6 ⟨2753, 2757, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_178 :
    m9t05_05ba_evBoxOk 6 ⟨2757, 2761, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_179 :
    m9t05_05ba_evBoxOk 6 ⟨2761, 2765, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_180 :
    m9t05_05ba_evBoxOk 6 ⟨2765, 2769, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_181 :
    m9t05_05ba_evBoxOk 6 ⟨2769, 2773, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_182 :
    m9t05_05ba_evBoxOk 6 ⟨2773, 2777, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_183 :
    m9t05_05ba_evBoxOk 6 ⟨2777, 2781, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_184 :
    m9t05_05ba_evBoxOk 6 ⟨2781, 2785, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_185 :
    m9t05_05ba_evBoxOk 6 ⟨2785, 2789, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_186 :
    m9t05_05ba_evBoxOk 6 ⟨2789, 2793, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_187 :
    m9t05_05ba_evBoxOk 6 ⟨2793, 2797, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_188 :
    m9t05_05ba_evBoxOk 6 ⟨2797, 2801, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_189 :
    m9t05_05ba_evBoxOk 6 ⟨2801, 2805, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_190 :
    m9t05_05ba_evBoxOk 6 ⟨2805, 2809, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_191 :
    m9t05_05ba_evBoxOk 6 ⟨2809, 2813, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_192 :
    m9t05_05ba_evBoxOk 6 ⟨2813, 2817, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_193 :
    m9t05_05ba_evBoxOk 6 ⟨2817, 2821, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_194 :
    m9t05_05ba_evBoxOk 6 ⟨2821, 2825, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_195 :
    m9t05_05ba_evBoxOk 6 ⟨2825, 2833, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_196 :
    m9t05_05ba_evBoxOk 6 ⟨2833, 2841, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_197 :
    m9t05_05ba_evBoxOk 6 ⟨2841, 2849, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_198 :
    m9t05_05ba_evBoxOk 6 ⟨2849, 2857, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_199 :
    m9t05_05ba_evBoxOk 6 ⟨2857, 2865, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_200 :
    m9t05_05ba_evBoxOk 6 ⟨2865, 2873, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_201 :
    m9t05_05ba_evBoxOk 6 ⟨2873, 2881, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_202 :
    m9t05_05ba_evBoxOk 6 ⟨2881, 2889, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_203 :
    m9t05_05ba_evBoxOk 6 ⟨2889, 2897, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_204 :
    m9t05_05ba_evBoxOk 6 ⟨2897, 2905, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_205 :
    m9t05_05ba_evBoxOk 6 ⟨2905, 2913, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_206 :
    m9t05_05ba_evBoxOk 6 ⟨2913, 2921, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_207 :
    m9t05_05ba_evBoxOk 6 ⟨2921, 2929, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_208 :
    m9t05_05ba_evBoxOk 6 ⟨2929, 2937, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_209 :
    m9t05_05ba_evBoxOk 6 ⟨2937, 2945, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_210 :
    m9t05_05ba_evBoxOk 6 ⟨2945, 2953, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_211 :
    m9t05_05ba_evBoxOk 6 ⟨2953, 2961, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_212 :
    m9t05_05ba_evBoxOk 6 ⟨2961, 2969, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_213 :
    m9t05_05ba_evBoxOk 6 ⟨2969, 2977, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_214 :
    m9t05_05ba_evBoxOk 6 ⟨2977, 2985, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_215 :
    m9t05_05ba_evBoxOk 6 ⟨2985, 2993, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_216 :
    m9t05_05ba_evBoxOk 6 ⟨2993, 3001, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_217 :
    m9t05_05ba_evBoxOk 6 ⟨3001, 3017, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_218 :
    m9t05_05ba_evBoxOk 6 ⟨3017, 3033, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_219 :
    m9t05_05ba_evBoxOk 6 ⟨3033, 3049, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_220 :
    m9t05_05ba_evBoxOk 6 ⟨3049, 3065, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_221 :
    m9t05_05ba_evBoxOk 6 ⟨3065, 3081, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_222 :
    m9t05_05ba_evBoxOk 6 ⟨3081, 3097, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_223 :
    m9t05_05ba_evBoxOk 6 ⟨3097, 3113, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_224 :
    m9t05_05ba_evBoxOk 6 ⟨3113, 3129, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_225 :
    m9t05_05ba_evBoxOk 6 ⟨3129, 3145, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_226 :
    m9t05_05ba_evBoxOk 6 ⟨3145, 3161, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_227 :
    m9t05_05ba_evBoxOk 6 ⟨3161, 3177, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_228 :
    m9t05_05ba_evBoxOk 6 ⟨3177, 3193, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_229 :
    m9t05_05ba_evBoxOk 6 ⟨3193, 3209, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_230 :
    m9t05_05ba_evBoxOk 6 ⟨3209, 3225, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_231 :
    m9t05_05ba_evBoxOk 6 ⟨3225, 3241, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_232 :
    m9t05_05ba_evBoxOk 6 ⟨3241, 3257, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_233 :
    m9t05_05ba_evBoxOk 6 ⟨3257, 3273, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_234 :
    m9t05_05ba_evBoxOk 6 ⟨3273, 3289, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_235 :
    m9t05_05ba_evBoxOk 6 ⟨3289, 3305, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_236 :
    m9t05_05ba_evBoxOk 6 ⟨3305, 3321, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_237 :
    m9t05_05ba_evBoxOk 6 ⟨3321, 3353, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_238 :
    m9t05_05ba_evBoxOk 6 ⟨3353, 3385, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_239 :
    m9t05_05ba_evBoxOk 6 ⟨3385, 3417, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_240 :
    m9t05_05ba_evBoxOk 6 ⟨3417, 3449, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_241 :
    m9t05_05ba_evBoxOk 6 ⟨3449, 3481, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_242 :
    m9t05_05ba_evBoxOk 6 ⟨3481, 3513, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_243 :
    m9t05_05ba_evBoxOk 6 ⟨3513, 3545, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_244 :
    m9t05_05ba_evBoxOk 6 ⟨3545, 3577, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_245 :
    m9t05_05ba_evBoxOk 6 ⟨3577, 3609, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_246 :
    m9t05_05ba_evBoxOk 6 ⟨3609, 3641, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_247 :
    m9t05_05ba_evBoxOk 6 ⟨3641, 3673, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_248 :
    m9t05_05ba_evBoxOk 6 ⟨3673, 3705, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_249 :
    m9t05_05ba_evBoxOk 6 ⟨3705, 3737, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_250 :
    m9t05_05ba_evBoxOk 6 ⟨3737, 3769, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_251 :
    m9t05_05ba_evBoxOk 6 ⟨3769, 3801, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_252 :
    m9t05_05ba_evBoxOk 6 ⟨3801, 3833, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_253 :
    m9t05_05ba_evBoxOk 6 ⟨3833, 3865, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_254 :
    m9t05_05ba_evBoxOk 6 ⟨3865, 3897, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_255 :
    m9t05_05ba_evBoxOk 6 ⟨3897, 3961, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_256 :
    m9t05_05ba_evBoxOk 6 ⟨3961, 4025, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_257 :
    m9t05_05ba_evBoxOk 6 ⟨4025, 4089, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_258 :
    m9t05_05ba_evBoxOk 6 ⟨4089, 4153, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_259 :
    m9t05_05ba_evBoxOk 6 ⟨4153, 4217, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_260 :
    m9t05_05ba_evBoxOk 6 ⟨4217, 4281, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_261 :
    m9t05_05ba_evBoxOk 6 ⟨4281, 4345, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_262 :
    m9t05_05ba_evBoxOk 6 ⟨4345, 4409, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_263 :
    m9t05_05ba_evBoxOk 6 ⟨4409, 4473, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_264 :
    m9t05_05ba_evBoxOk 6 ⟨4473, 4537, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_265 :
    m9t05_05ba_evBoxOk 6 ⟨4537, 4601, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_266 :
    m9t05_05ba_evBoxOk 6 ⟨4601, 4665, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_267 :
    m9t05_05ba_evBoxOk 6 ⟨4665, 4729, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_268 :
    m9t05_05ba_evBoxOk 6 ⟨4729, 4793, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_269 :
    m9t05_05ba_evBoxOk 6 ⟨4793, 4857, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_270 :
    m9t05_05ba_evBoxOk 6 ⟨4857, 4985, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_271 :
    m9t05_05ba_evBoxOk 6 ⟨4985, 5113, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_272 :
    m9t05_05ba_evBoxOk 6 ⟨5113, 5241, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_273 :
    m9t05_05ba_evBoxOk 6 ⟨5241, 5369, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_274 :
    m9t05_05ba_evBoxOk 6 ⟨5369, 5497, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_275 :
    m9t05_05ba_evBoxOk 6 ⟨5497, 5625, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_276 :
    m9t05_05ba_evBoxOk 6 ⟨5625, 5753, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_277 :
    m9t05_05ba_evBoxOk 6 ⟨5753, 5881, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_278 :
    m9t05_05ba_evBoxOk 6 ⟨5881, 6009, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_279 :
    m9t05_05ba_evBoxOk 6 ⟨6009, 6137, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_280 :
    m9t05_05ba_evBoxOk 6 ⟨6137, 6265, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_281 :
    m9t05_05ba_evBoxOk 6 ⟨6265, 6393, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_282 :
    m9t05_05ba_evBoxOk 6 ⟨6393, 6521, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_283 :
    m9t05_05ba_evBoxOk 6 ⟨6521, 6649, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_284 :
    m9t05_05ba_evBoxOk 6 ⟨6649, 6905, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_285 :
    m9t05_05ba_evBoxOk 6 ⟨6905, 7161, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_286 :
    m9t05_05ba_evBoxOk 6 ⟨7161, 7417, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_287 :
    m9t05_05ba_evBoxOk 6 ⟨7417, 7673, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_288 :
    m9t05_05ba_evBoxOk 6 ⟨7673, 7929, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_289 :
    m9t05_05ba_evBoxOk 6 ⟨7929, 8185, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_290 :
    m9t05_05ba_evBoxOk 6 ⟨8185, 8441, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_291 :
    m9t05_05ba_evBoxOk 6 ⟨8441, 8697, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_292 :
    m9t05_05ba_evBoxOk 6 ⟨8697, 8953, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_293 :
    m9t05_05ba_evBoxOk 6 ⟨8953, 9209, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_294 :
    m9t05_05ba_evBoxOk 6 ⟨9209, 9465, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_295 :
    m9t05_05ba_evBoxOk 6 ⟨9465, 9721, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_296 :
    m9t05_05ba_evBoxOk 6 ⟨9721, 9977, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_297 :
    m9t05_05ba_evBoxOk 6 ⟨9977, 10233, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_298 :
    m9t05_05ba_evBoxOk 6 ⟨10233, 10489, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_299 :
    m9t05_05ba_evBoxOk 6 ⟨10489, 10745, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_300 :
    m9t05_05ba_evBoxOk 6 ⟨10745, 11001, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_301 :
    m9t05_05ba_evBoxOk 6 ⟨11001, 11513, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_302 :
    m9t05_05ba_evBoxOk 6 ⟨23026, 23801, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_303 :
    m9t05_05ba_evBoxOk 6 ⟨23801, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05_05ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      2105 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      7 1 (m9t05_05ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_59 <|
  hr
private theorem m9t05_05ba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      2429 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      2105 256 (m9t05_05ba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_119 <|
  hr
private theorem m9t05_05ba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      2765 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      2429 256 (m9t05_05ba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_179 <|
  hr
private theorem m9t05_05ba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      3417 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      2765 256 (m9t05_05ba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_239 <|
  hr
private theorem m9t05_05ba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      10745 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      3417 256 (m9t05_05ba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_299 <|
  hr
private theorem m9t05_05ba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      10745 256 m9t05_05ba_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05_05ba_ev6_303 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t05_05ba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05ba_m11 m9t05_05ba_m12 m9t05_05ba_m22
      m9t05_05ba_m11Col m9t05_05ba_m12Col m9t05_05ba_m22Col
      m9t05_05ba_hsI m9t05_05ba_hσI m9t05_05ba_heI
      6 48 1
      7 1 m9t05_05ba_ev6_boxes = true :=
  m9t05_05ba_ev6_ok_s0 <|
  m9t05_05ba_ev6_ok_s1 <|
  m9t05_05ba_ev6_ok_s2 <|
  m9t05_05ba_ev6_ok_s3 <|
  m9t05_05ba_ev6_ok_s4 <|
  m9t05_05ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
