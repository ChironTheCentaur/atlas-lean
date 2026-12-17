/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abbCore

/-!
# Mixed Even Chunk 3 for `[0.517531,0.517563]x[1.3998,1.3999]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6rsm_02abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02abb_ev6_0 :
    b6rsm_02abb_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_1 :
    b6rsm_02abb_evBoxOk 6 ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_2 :
    b6rsm_02abb_evBoxOk 6 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_3 :
    b6rsm_02abb_evBoxOk 6 ⟨1797, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_4 :
    b6rsm_02abb_evBoxOk 6 ⟨1799, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_5 :
    b6rsm_02abb_evBoxOk 6 ⟨1801, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_6 :
    b6rsm_02abb_evBoxOk 6 ⟨1805, 1809, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_7 :
    b6rsm_02abb_evBoxOk 6 ⟨1809, 1813, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_8 :
    b6rsm_02abb_evBoxOk 6 ⟨1813, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_9 :
    b6rsm_02abb_evBoxOk 6 ⟨1817, 1821, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_10 :
    b6rsm_02abb_evBoxOk 6 ⟨1821, 1825, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_11 :
    b6rsm_02abb_evBoxOk 6 ⟨1825, 1829, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_12 :
    b6rsm_02abb_evBoxOk 6 ⟨1829, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_13 :
    b6rsm_02abb_evBoxOk 6 ⟨1837, 1845, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_14 :
    b6rsm_02abb_evBoxOk 6 ⟨1845, 1853, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_15 :
    b6rsm_02abb_evBoxOk 6 ⟨1853, 1861, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_16 :
    b6rsm_02abb_evBoxOk 6 ⟨1861, 1869, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_17 :
    b6rsm_02abb_evBoxOk 6 ⟨1869, 1877, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_18 :
    b6rsm_02abb_evBoxOk 6 ⟨1877, 1885, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_19 :
    b6rsm_02abb_evBoxOk 6 ⟨1885, 1893, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_20 :
    b6rsm_02abb_evBoxOk 6 ⟨1893, 1901, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_21 :
    b6rsm_02abb_evBoxOk 6 ⟨1901, 1909, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_22 :
    b6rsm_02abb_evBoxOk 6 ⟨1909, 1917, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_23 :
    b6rsm_02abb_evBoxOk 6 ⟨1917, 1925, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_24 :
    b6rsm_02abb_evBoxOk 6 ⟨1925, 1933, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_25 :
    b6rsm_02abb_evBoxOk 6 ⟨1933, 1941, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_26 :
    b6rsm_02abb_evBoxOk 6 ⟨1941, 1949, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_27 :
    b6rsm_02abb_evBoxOk 6 ⟨1949, 1957, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_28 :
    b6rsm_02abb_evBoxOk 6 ⟨1957, 1965, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_29 :
    b6rsm_02abb_evBoxOk 6 ⟨1965, 1973, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_30 :
    b6rsm_02abb_evBoxOk 6 ⟨1973, 1981, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_31 :
    b6rsm_02abb_evBoxOk 6 ⟨1981, 1989, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_32 :
    b6rsm_02abb_evBoxOk 6 ⟨1989, 1997, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_33 :
    b6rsm_02abb_evBoxOk 6 ⟨1997, 2005, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_34 :
    b6rsm_02abb_evBoxOk 6 ⟨2005, 2013, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_35 :
    b6rsm_02abb_evBoxOk 6 ⟨2013, 2021, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_36 :
    b6rsm_02abb_evBoxOk 6 ⟨2021, 2029, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_37 :
    b6rsm_02abb_evBoxOk 6 ⟨2029, 2037, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_38 :
    b6rsm_02abb_evBoxOk 6 ⟨2037, 2045, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_39 :
    b6rsm_02abb_evBoxOk 6 ⟨2045, 2053, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_40 :
    b6rsm_02abb_evBoxOk 6 ⟨2053, 2061, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_41 :
    b6rsm_02abb_evBoxOk 6 ⟨2061, 2069, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_42 :
    b6rsm_02abb_evBoxOk 6 ⟨2069, 2077, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_43 :
    b6rsm_02abb_evBoxOk 6 ⟨2077, 2085, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_44 :
    b6rsm_02abb_evBoxOk 6 ⟨2085, 2093, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_45 :
    b6rsm_02abb_evBoxOk 6 ⟨2093, 2101, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_46 :
    b6rsm_02abb_evBoxOk 6 ⟨2101, 2109, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_47 :
    b6rsm_02abb_evBoxOk 6 ⟨2109, 2117, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_48 :
    b6rsm_02abb_evBoxOk 6 ⟨2117, 2125, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_49 :
    b6rsm_02abb_evBoxOk 6 ⟨2125, 2133, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_50 :
    b6rsm_02abb_evBoxOk 6 ⟨2133, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_51 :
    b6rsm_02abb_evBoxOk 6 ⟨2137, 2141, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_52 :
    b6rsm_02abb_evBoxOk 6 ⟨2141, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_53 :
    b6rsm_02abb_evBoxOk 6 ⟨2145, 2149, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_54 :
    b6rsm_02abb_evBoxOk 6 ⟨2149, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_55 :
    b6rsm_02abb_evBoxOk 6 ⟨2153, 2157, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_56 :
    b6rsm_02abb_evBoxOk 6 ⟨2157, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_57 :
    b6rsm_02abb_evBoxOk 6 ⟨2161, 2165, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_58 :
    b6rsm_02abb_evBoxOk 6 ⟨2165, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_59 :
    b6rsm_02abb_evBoxOk 6 ⟨2169, 2173, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_60 :
    b6rsm_02abb_evBoxOk 6 ⟨2173, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_61 :
    b6rsm_02abb_evBoxOk 6 ⟨2177, 2185, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_62 :
    b6rsm_02abb_evBoxOk 6 ⟨2185, 2193, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_63 :
    b6rsm_02abb_evBoxOk 6 ⟨2193, 2201, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_64 :
    b6rsm_02abb_evBoxOk 6 ⟨2201, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_65 :
    b6rsm_02abb_evBoxOk 6 ⟨2209, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_66 :
    b6rsm_02abb_evBoxOk 6 ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_67 :
    b6rsm_02abb_evBoxOk 6 ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_68 :
    b6rsm_02abb_evBoxOk 6 ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_69 :
    b6rsm_02abb_evBoxOk 6 ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_70 :
    b6rsm_02abb_evBoxOk 6 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_71 :
    b6rsm_02abb_evBoxOk 6 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_72 :
    b6rsm_02abb_evBoxOk 6 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_73 :
    b6rsm_02abb_evBoxOk 6 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_74 :
    b6rsm_02abb_evBoxOk 6 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_75 :
    b6rsm_02abb_evBoxOk 6 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_76 :
    b6rsm_02abb_evBoxOk 6 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_77 :
    b6rsm_02abb_evBoxOk 6 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_78 :
    b6rsm_02abb_evBoxOk 6 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_79 :
    b6rsm_02abb_evBoxOk 6 ⟨2321, 2329, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_80 :
    b6rsm_02abb_evBoxOk 6 ⟨2329, 2337, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_81 :
    b6rsm_02abb_evBoxOk 6 ⟨2337, 2345, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_82 :
    b6rsm_02abb_evBoxOk 6 ⟨2345, 2353, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_83 :
    b6rsm_02abb_evBoxOk 6 ⟨2353, 2361, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_84 :
    b6rsm_02abb_evBoxOk 6 ⟨2361, 2369, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_85 :
    b6rsm_02abb_evBoxOk 6 ⟨2369, 2377, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_86 :
    b6rsm_02abb_evBoxOk 6 ⟨2377, 2385, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_87 :
    b6rsm_02abb_evBoxOk 6 ⟨2385, 2393, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_88 :
    b6rsm_02abb_evBoxOk 6 ⟨2393, 2401, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_89 :
    b6rsm_02abb_evBoxOk 6 ⟨2401, 2409, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_90 :
    b6rsm_02abb_evBoxOk 6 ⟨2409, 2417, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_91 :
    b6rsm_02abb_evBoxOk 6 ⟨2417, 2425, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_92 :
    b6rsm_02abb_evBoxOk 6 ⟨2425, 2433, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_93 :
    b6rsm_02abb_evBoxOk 6 ⟨2433, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_94 :
    b6rsm_02abb_evBoxOk 6 ⟨2441, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_95 :
    b6rsm_02abb_evBoxOk 6 ⟨2449, 2457, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_96 :
    b6rsm_02abb_evBoxOk 6 ⟨2457, 2465, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_97 :
    b6rsm_02abb_evBoxOk 6 ⟨2465, 2473, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_98 :
    b6rsm_02abb_evBoxOk 6 ⟨2473, 2481, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_99 :
    b6rsm_02abb_evBoxOk 6 ⟨2481, 2489, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_100 :
    b6rsm_02abb_evBoxOk 6 ⟨2489, 2497, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_101 :
    b6rsm_02abb_evBoxOk 6 ⟨2497, 2505, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_102 :
    b6rsm_02abb_evBoxOk 6 ⟨2505, 2513, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_103 :
    b6rsm_02abb_evBoxOk 6 ⟨2513, 2521, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_104 :
    b6rsm_02abb_evBoxOk 6 ⟨2521, 2529, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_105 :
    b6rsm_02abb_evBoxOk 6 ⟨2529, 2537, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_106 :
    b6rsm_02abb_evBoxOk 6 ⟨2537, 2545, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_107 :
    b6rsm_02abb_evBoxOk 6 ⟨2545, 2553, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_108 :
    b6rsm_02abb_evBoxOk 6 ⟨2553, 2561, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_109 :
    b6rsm_02abb_evBoxOk 6 ⟨2561, 2569, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_110 :
    b6rsm_02abb_evBoxOk 6 ⟨2569, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_111 :
    b6rsm_02abb_evBoxOk 6 ⟨2573, 2577, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_112 :
    b6rsm_02abb_evBoxOk 6 ⟨2577, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_113 :
    b6rsm_02abb_evBoxOk 6 ⟨2581, 2585, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_114 :
    b6rsm_02abb_evBoxOk 6 ⟨2585, 2589, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_115 :
    b6rsm_02abb_evBoxOk 6 ⟨2589, 2593, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_116 :
    b6rsm_02abb_evBoxOk 6 ⟨2593, 2597, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_117 :
    b6rsm_02abb_evBoxOk 6 ⟨2597, 2601, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_118 :
    b6rsm_02abb_evBoxOk 6 ⟨2601, 2605, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_119 :
    b6rsm_02abb_evBoxOk 6 ⟨2605, 2609, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_120 :
    b6rsm_02abb_evBoxOk 6 ⟨2609, 2613, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_121 :
    b6rsm_02abb_evBoxOk 6 ⟨2613, 2617, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_122 :
    b6rsm_02abb_evBoxOk 6 ⟨2617, 2621, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_123 :
    b6rsm_02abb_evBoxOk 6 ⟨2621, 2625, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_124 :
    b6rsm_02abb_evBoxOk 6 ⟨2625, 2629, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_125 :
    b6rsm_02abb_evBoxOk 6 ⟨2629, 2633, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_126 :
    b6rsm_02abb_evBoxOk 6 ⟨2633, 2637, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_127 :
    b6rsm_02abb_evBoxOk 6 ⟨2637, 2641, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_128 :
    b6rsm_02abb_evBoxOk 6 ⟨2641, 2645, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_129 :
    b6rsm_02abb_evBoxOk 6 ⟨2645, 2649, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_130 :
    b6rsm_02abb_evBoxOk 6 ⟨2649, 2653, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_131 :
    b6rsm_02abb_evBoxOk 6 ⟨2653, 2657, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_132 :
    b6rsm_02abb_evBoxOk 6 ⟨2657, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_133 :
    b6rsm_02abb_evBoxOk 6 ⟨2659, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_134 :
    b6rsm_02abb_evBoxOk 6 ⟨2661, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_135 :
    b6rsm_02abb_evBoxOk 6 ⟨2663, 2665, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_136 :
    b6rsm_02abb_evBoxOk 6 ⟨2665, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_137 :
    b6rsm_02abb_evBoxOk 6 ⟨2667, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_138 :
    b6rsm_02abb_evBoxOk 6 ⟨2669, 2673, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_139 :
    b6rsm_02abb_evBoxOk 6 ⟨2673, 2677, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_140 :
    b6rsm_02abb_evBoxOk 6 ⟨2677, 2681, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_141 :
    b6rsm_02abb_evBoxOk 6 ⟨2681, 2685, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_142 :
    b6rsm_02abb_evBoxOk 6 ⟨2685, 2689, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_143 :
    b6rsm_02abb_evBoxOk 6 ⟨2689, 2693, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_144 :
    b6rsm_02abb_evBoxOk 6 ⟨2693, 2697, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_145 :
    b6rsm_02abb_evBoxOk 6 ⟨2697, 2701, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_146 :
    b6rsm_02abb_evBoxOk 6 ⟨2701, 2705, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_147 :
    b6rsm_02abb_evBoxOk 6 ⟨2705, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_148 :
    b6rsm_02abb_evBoxOk 6 ⟨2709, 2713, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_149 :
    b6rsm_02abb_evBoxOk 6 ⟨2713, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_150 :
    b6rsm_02abb_evBoxOk 6 ⟨2717, 2721, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_151 :
    b6rsm_02abb_evBoxOk 6 ⟨2721, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_152 :
    b6rsm_02abb_evBoxOk 6 ⟨2725, 2729, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_153 :
    b6rsm_02abb_evBoxOk 6 ⟨2729, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_154 :
    b6rsm_02abb_evBoxOk 6 ⟨2733, 2737, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_155 :
    b6rsm_02abb_evBoxOk 6 ⟨2737, 2741, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_156 :
    b6rsm_02abb_evBoxOk 6 ⟨2741, 2745, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_157 :
    b6rsm_02abb_evBoxOk 6 ⟨2745, 2749, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_158 :
    b6rsm_02abb_evBoxOk 6 ⟨2749, 2753, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_159 :
    b6rsm_02abb_evBoxOk 6 ⟨2753, 2761, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_160 :
    b6rsm_02abb_evBoxOk 6 ⟨2761, 2769, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_161 :
    b6rsm_02abb_evBoxOk 6 ⟨2769, 2777, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_162 :
    b6rsm_02abb_evBoxOk 6 ⟨2777, 2785, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_163 :
    b6rsm_02abb_evBoxOk 6 ⟨2785, 2793, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_164 :
    b6rsm_02abb_evBoxOk 6 ⟨2793, 2801, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_165 :
    b6rsm_02abb_evBoxOk 6 ⟨2801, 2809, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_166 :
    b6rsm_02abb_evBoxOk 6 ⟨2809, 2817, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_167 :
    b6rsm_02abb_evBoxOk 6 ⟨2817, 2825, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_168 :
    b6rsm_02abb_evBoxOk 6 ⟨2825, 2833, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_169 :
    b6rsm_02abb_evBoxOk 6 ⟨2833, 2841, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_170 :
    b6rsm_02abb_evBoxOk 6 ⟨2841, 2849, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_171 :
    b6rsm_02abb_evBoxOk 6 ⟨2849, 2857, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_172 :
    b6rsm_02abb_evBoxOk 6 ⟨2857, 2865, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_173 :
    b6rsm_02abb_evBoxOk 6 ⟨2865, 2873, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_174 :
    b6rsm_02abb_evBoxOk 6 ⟨2873, 2881, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_175 :
    b6rsm_02abb_evBoxOk 6 ⟨2881, 2889, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_176 :
    b6rsm_02abb_evBoxOk 6 ⟨2889, 2897, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_177 :
    b6rsm_02abb_evBoxOk 6 ⟨2897, 2905, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_178 :
    b6rsm_02abb_evBoxOk 6 ⟨2905, 2913, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_179 :
    b6rsm_02abb_evBoxOk 6 ⟨2913, 2921, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_180 :
    b6rsm_02abb_evBoxOk 6 ⟨2921, 2929, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_181 :
    b6rsm_02abb_evBoxOk 6 ⟨2929, 2945, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_182 :
    b6rsm_02abb_evBoxOk 6 ⟨2945, 2961, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_183 :
    b6rsm_02abb_evBoxOk 6 ⟨2961, 2977, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_184 :
    b6rsm_02abb_evBoxOk 6 ⟨2977, 2993, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_185 :
    b6rsm_02abb_evBoxOk 6 ⟨2993, 3009, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_186 :
    b6rsm_02abb_evBoxOk 6 ⟨3009, 3025, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_187 :
    b6rsm_02abb_evBoxOk 6 ⟨3025, 3041, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_188 :
    b6rsm_02abb_evBoxOk 6 ⟨3041, 3057, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_189 :
    b6rsm_02abb_evBoxOk 6 ⟨3057, 3073, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_190 :
    b6rsm_02abb_evBoxOk 6 ⟨3073, 3089, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_191 :
    b6rsm_02abb_evBoxOk 6 ⟨3089, 3105, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_192 :
    b6rsm_02abb_evBoxOk 6 ⟨3105, 3121, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_193 :
    b6rsm_02abb_evBoxOk 6 ⟨3121, 3137, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_194 :
    b6rsm_02abb_evBoxOk 6 ⟨3137, 3153, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_195 :
    b6rsm_02abb_evBoxOk 6 ⟨3153, 3169, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_196 :
    b6rsm_02abb_evBoxOk 6 ⟨3169, 3185, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_197 :
    b6rsm_02abb_evBoxOk 6 ⟨3185, 3201, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_198 :
    b6rsm_02abb_evBoxOk 6 ⟨3201, 3217, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_199 :
    b6rsm_02abb_evBoxOk 6 ⟨3217, 3233, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_200 :
    b6rsm_02abb_evBoxOk 6 ⟨3233, 3249, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_201 :
    b6rsm_02abb_evBoxOk 6 ⟨3249, 3265, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_202 :
    b6rsm_02abb_evBoxOk 6 ⟨3265, 3281, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_203 :
    b6rsm_02abb_evBoxOk 6 ⟨3281, 3297, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_204 :
    b6rsm_02abb_evBoxOk 6 ⟨3297, 3313, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_205 :
    b6rsm_02abb_evBoxOk 6 ⟨3313, 3329, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_206 :
    b6rsm_02abb_evBoxOk 6 ⟨3329, 3361, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_207 :
    b6rsm_02abb_evBoxOk 6 ⟨3361, 3393, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_208 :
    b6rsm_02abb_evBoxOk 6 ⟨3393, 3425, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_209 :
    b6rsm_02abb_evBoxOk 6 ⟨3425, 3457, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_210 :
    b6rsm_02abb_evBoxOk 6 ⟨3457, 3489, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_211 :
    b6rsm_02abb_evBoxOk 6 ⟨3489, 3521, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_212 :
    b6rsm_02abb_evBoxOk 6 ⟨3521, 3553, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_213 :
    b6rsm_02abb_evBoxOk 6 ⟨3553, 3585, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_214 :
    b6rsm_02abb_evBoxOk 6 ⟨3585, 3617, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_215 :
    b6rsm_02abb_evBoxOk 6 ⟨3617, 3649, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_216 :
    b6rsm_02abb_evBoxOk 6 ⟨3649, 3681, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_217 :
    b6rsm_02abb_evBoxOk 6 ⟨3681, 3713, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_218 :
    b6rsm_02abb_evBoxOk 6 ⟨3713, 3745, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_219 :
    b6rsm_02abb_evBoxOk 6 ⟨3745, 3777, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_220 :
    b6rsm_02abb_evBoxOk 6 ⟨3777, 3809, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_221 :
    b6rsm_02abb_evBoxOk 6 ⟨3809, 3841, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_222 :
    b6rsm_02abb_evBoxOk 6 ⟨3841, 3873, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_223 :
    b6rsm_02abb_evBoxOk 6 ⟨3873, 3905, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_224 :
    b6rsm_02abb_evBoxOk 6 ⟨3905, 3937, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_225 :
    b6rsm_02abb_evBoxOk 6 ⟨3937, 3969, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_226 :
    b6rsm_02abb_evBoxOk 6 ⟨3969, 4001, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_227 :
    b6rsm_02abb_evBoxOk 6 ⟨4001, 4033, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_228 :
    b6rsm_02abb_evBoxOk 6 ⟨4033, 4065, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_229 :
    b6rsm_02abb_evBoxOk 6 ⟨4065, 4097, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_230 :
    b6rsm_02abb_evBoxOk 6 ⟨4097, 4161, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_231 :
    b6rsm_02abb_evBoxOk 6 ⟨4161, 4225, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_232 :
    b6rsm_02abb_evBoxOk 6 ⟨4225, 4289, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_233 :
    b6rsm_02abb_evBoxOk 6 ⟨4289, 4353, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_234 :
    b6rsm_02abb_evBoxOk 6 ⟨4353, 4417, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_235 :
    b6rsm_02abb_evBoxOk 6 ⟨4417, 4481, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_236 :
    b6rsm_02abb_evBoxOk 6 ⟨4481, 4545, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_237 :
    b6rsm_02abb_evBoxOk 6 ⟨4545, 4609, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_238 :
    b6rsm_02abb_evBoxOk 6 ⟨4609, 4673, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_239 :
    b6rsm_02abb_evBoxOk 6 ⟨4673, 4737, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_240 :
    b6rsm_02abb_evBoxOk 6 ⟨4737, 4801, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_241 :
    b6rsm_02abb_evBoxOk 6 ⟨4801, 4865, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_242 :
    b6rsm_02abb_evBoxOk 6 ⟨4865, 4929, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_243 :
    b6rsm_02abb_evBoxOk 6 ⟨4929, 4993, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_244 :
    b6rsm_02abb_evBoxOk 6 ⟨4993, 5057, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_245 :
    b6rsm_02abb_evBoxOk 6 ⟨5057, 5121, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_246 :
    b6rsm_02abb_evBoxOk 6 ⟨5121, 5185, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_247 :
    b6rsm_02abb_evBoxOk 6 ⟨5185, 5249, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_248 :
    b6rsm_02abb_evBoxOk 6 ⟨5249, 5313, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_249 :
    b6rsm_02abb_evBoxOk 6 ⟨5313, 5377, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_250 :
    b6rsm_02abb_evBoxOk 6 ⟨5377, 5505, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_251 :
    b6rsm_02abb_evBoxOk 6 ⟨5505, 5633, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_252 :
    b6rsm_02abb_evBoxOk 6 ⟨5633, 5761, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_253 :
    b6rsm_02abb_evBoxOk 6 ⟨5761, 5889, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_254 :
    b6rsm_02abb_evBoxOk 6 ⟨5889, 6017, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_255 :
    b6rsm_02abb_evBoxOk 6 ⟨6017, 6145, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_256 :
    b6rsm_02abb_evBoxOk 6 ⟨6145, 6273, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_257 :
    b6rsm_02abb_evBoxOk 6 ⟨6273, 6401, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_258 :
    b6rsm_02abb_evBoxOk 6 ⟨6401, 6529, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_259 :
    b6rsm_02abb_evBoxOk 6 ⟨6529, 6657, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_260 :
    b6rsm_02abb_evBoxOk 6 ⟨6657, 6785, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_261 :
    b6rsm_02abb_evBoxOk 6 ⟨6785, 6913, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_262 :
    b6rsm_02abb_evBoxOk 6 ⟨6913, 7041, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_263 :
    b6rsm_02abb_evBoxOk 6 ⟨7041, 7169, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_264 :
    b6rsm_02abb_evBoxOk 6 ⟨7169, 7297, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_265 :
    b6rsm_02abb_evBoxOk 6 ⟨7297, 7425, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_266 :
    b6rsm_02abb_evBoxOk 6 ⟨7425, 7553, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_267 :
    b6rsm_02abb_evBoxOk 6 ⟨7553, 7681, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_268 :
    b6rsm_02abb_evBoxOk 6 ⟨7681, 7809, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_269 :
    b6rsm_02abb_evBoxOk 6 ⟨7809, 8065, 256, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_270 :
    b6rsm_02abb_evBoxOk 6 ⟨8065, 8321, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_271 :
    b6rsm_02abb_evBoxOk 6 ⟨8321, 8577, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_272 :
    b6rsm_02abb_evBoxOk 6 ⟨8577, 8833, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_273 :
    b6rsm_02abb_evBoxOk 6 ⟨8833, 9089, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_274 :
    b6rsm_02abb_evBoxOk 6 ⟨9089, 9345, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_275 :
    b6rsm_02abb_evBoxOk 6 ⟨9345, 9601, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_276 :
    b6rsm_02abb_evBoxOk 6 ⟨9601, 9857, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_277 :
    b6rsm_02abb_evBoxOk 6 ⟨9857, 10113, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_278 :
    b6rsm_02abb_evBoxOk 6 ⟨10113, 10369, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_279 :
    b6rsm_02abb_evBoxOk 6 ⟨10369, 10625, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_280 :
    b6rsm_02abb_evBoxOk 6 ⟨10625, 10881, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_281 :
    b6rsm_02abb_evBoxOk 6 ⟨10881, 11137, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_282 :
    b6rsm_02abb_evBoxOk 6 ⟨11137, 11393, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_283 :
    b6rsm_02abb_evBoxOk 6 ⟨11393, 11649, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_284 :
    b6rsm_02abb_evBoxOk 6 ⟨11649, 11905, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_285 :
    b6rsm_02abb_evBoxOk 6 ⟨11905, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      6 48 1
      2173 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      6 48 1
      7 1 (b6rsm_02abb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_59 <|
  hr
private theorem b6rsm_02abb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      6 48 1
      2609 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      6 48 1
      2173 256 (b6rsm_02abb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_119 <|
  hr
private theorem b6rsm_02abb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      6 48 1
      2921 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      6 48 1
      2609 256 (b6rsm_02abb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_179 <|
  hr
private theorem b6rsm_02abb_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      6 48 1
      4737 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      6 48 1
      2921 256 (b6rsm_02abb_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_239 <|
  hr
private theorem b6rsm_02abb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      6 48 1
      4737 256 b6rsm_02abb_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_ev6_285 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6rsm_02abb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_m11 b6rsm_02abb_m12 b6rsm_02abb_m22
      b6rsm_02abb_m11Col b6rsm_02abb_m12Col b6rsm_02abb_m22Col
      b6rsm_02abb_hsI b6rsm_02abb_hσI b6rsm_02abb_heI
      6 48 1
      7 1 b6rsm_02abb_ev6_boxes = true :=
  b6rsm_02abb_ev6_ok_s0 <|
  b6rsm_02abb_ev6_ok_s1 <|
  b6rsm_02abb_ev6_ok_s2 <|
  b6rsm_02abb_ev6_ok_s3 <|
  b6rsm_02abb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
