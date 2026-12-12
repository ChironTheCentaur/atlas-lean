/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S200Core

/-!
# Mixed Even Chunk 3 for `[0.517,0.5177]x[1.394,1.3945]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6s2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_00_ev6_0 :
    b6s2_00_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_1 :
    b6s2_00_evBoxOk 6 ⟨1793, 1795, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_2 :
    b6s2_00_evBoxOk 6 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_3 :
    b6s2_00_evBoxOk 6 ⟨1797, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_4 :
    b6s2_00_evBoxOk 6 ⟨1799, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_5 :
    b6s2_00_evBoxOk 6 ⟨1801, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_6 :
    b6s2_00_evBoxOk 6 ⟨1803, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_7 :
    b6s2_00_evBoxOk 6 ⟨1805, 1809, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_8 :
    b6s2_00_evBoxOk 6 ⟨1809, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_9 :
    b6s2_00_evBoxOk 6 ⟨1813, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_10 :
    b6s2_00_evBoxOk 6 ⟨1817, 1821, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_11 :
    b6s2_00_evBoxOk 6 ⟨1821, 1825, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_12 :
    b6s2_00_evBoxOk 6 ⟨1825, 1829, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_13 :
    b6s2_00_evBoxOk 6 ⟨1829, 1833, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_14 :
    b6s2_00_evBoxOk 6 ⟨1833, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_15 :
    b6s2_00_evBoxOk 6 ⟨1841, 1849, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_16 :
    b6s2_00_evBoxOk 6 ⟨1849, 1857, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_17 :
    b6s2_00_evBoxOk 6 ⟨1857, 1865, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_18 :
    b6s2_00_evBoxOk 6 ⟨1865, 1873, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_19 :
    b6s2_00_evBoxOk 6 ⟨1873, 1881, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_20 :
    b6s2_00_evBoxOk 6 ⟨1881, 1889, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_21 :
    b6s2_00_evBoxOk 6 ⟨1889, 1897, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_22 :
    b6s2_00_evBoxOk 6 ⟨1897, 1905, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_23 :
    b6s2_00_evBoxOk 6 ⟨1905, 1913, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_24 :
    b6s2_00_evBoxOk 6 ⟨1913, 1921, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_25 :
    b6s2_00_evBoxOk 6 ⟨1921, 1929, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_26 :
    b6s2_00_evBoxOk 6 ⟨1929, 1937, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_27 :
    b6s2_00_evBoxOk 6 ⟨1937, 1945, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_28 :
    b6s2_00_evBoxOk 6 ⟨1945, 1953, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_29 :
    b6s2_00_evBoxOk 6 ⟨1953, 1961, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_30 :
    b6s2_00_evBoxOk 6 ⟨1961, 1969, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_31 :
    b6s2_00_evBoxOk 6 ⟨1969, 1977, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_32 :
    b6s2_00_evBoxOk 6 ⟨1977, 1985, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_33 :
    b6s2_00_evBoxOk 6 ⟨1985, 1993, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_34 :
    b6s2_00_evBoxOk 6 ⟨1993, 2001, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_35 :
    b6s2_00_evBoxOk 6 ⟨2001, 2009, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_36 :
    b6s2_00_evBoxOk 6 ⟨2009, 2017, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_37 :
    b6s2_00_evBoxOk 6 ⟨2017, 2025, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_38 :
    b6s2_00_evBoxOk 6 ⟨2025, 2033, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_39 :
    b6s2_00_evBoxOk 6 ⟨2033, 2041, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_40 :
    b6s2_00_evBoxOk 6 ⟨2041, 2049, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_41 :
    b6s2_00_evBoxOk 6 ⟨2049, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_42 :
    b6s2_00_evBoxOk 6 ⟨2057, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_43 :
    b6s2_00_evBoxOk 6 ⟨2065, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_44 :
    b6s2_00_evBoxOk 6 ⟨2073, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_45 :
    b6s2_00_evBoxOk 6 ⟨2081, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_46 :
    b6s2_00_evBoxOk 6 ⟨2089, 2097, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_47 :
    b6s2_00_evBoxOk 6 ⟨2097, 2105, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_48 :
    b6s2_00_evBoxOk 6 ⟨2105, 2109, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_49 :
    b6s2_00_evBoxOk 6 ⟨2109, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_50 :
    b6s2_00_evBoxOk 6 ⟨2113, 2117, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_51 :
    b6s2_00_evBoxOk 6 ⟨2117, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_52 :
    b6s2_00_evBoxOk 6 ⟨2121, 2125, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_53 :
    b6s2_00_evBoxOk 6 ⟨2125, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_54 :
    b6s2_00_evBoxOk 6 ⟨2129, 2133, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_55 :
    b6s2_00_evBoxOk 6 ⟨2133, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_56 :
    b6s2_00_evBoxOk 6 ⟨2137, 2141, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_57 :
    b6s2_00_evBoxOk 6 ⟨2141, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_58 :
    b6s2_00_evBoxOk 6 ⟨2145, 2149, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_59 :
    b6s2_00_evBoxOk 6 ⟨2149, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_60 :
    b6s2_00_evBoxOk 6 ⟨2153, 2157, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_61 :
    b6s2_00_evBoxOk 6 ⟨2157, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_62 :
    b6s2_00_evBoxOk 6 ⟨2161, 2165, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_63 :
    b6s2_00_evBoxOk 6 ⟨2165, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_64 :
    b6s2_00_evBoxOk 6 ⟨2169, 2173, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_65 :
    b6s2_00_evBoxOk 6 ⟨2173, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_66 :
    b6s2_00_evBoxOk 6 ⟨2177, 2181, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_67 :
    b6s2_00_evBoxOk 6 ⟨2181, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_68 :
    b6s2_00_evBoxOk 6 ⟨2185, 2189, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_69 :
    b6s2_00_evBoxOk 6 ⟨2189, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_70 :
    b6s2_00_evBoxOk 6 ⟨2193, 2197, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_71 :
    b6s2_00_evBoxOk 6 ⟨2197, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_72 :
    b6s2_00_evBoxOk 6 ⟨2201, 2209, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_73 :
    b6s2_00_evBoxOk 6 ⟨2209, 2217, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_74 :
    b6s2_00_evBoxOk 6 ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_75 :
    b6s2_00_evBoxOk 6 ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_76 :
    b6s2_00_evBoxOk 6 ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_77 :
    b6s2_00_evBoxOk 6 ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_78 :
    b6s2_00_evBoxOk 6 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_79 :
    b6s2_00_evBoxOk 6 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_80 :
    b6s2_00_evBoxOk 6 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_81 :
    b6s2_00_evBoxOk 6 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_82 :
    b6s2_00_evBoxOk 6 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_83 :
    b6s2_00_evBoxOk 6 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_84 :
    b6s2_00_evBoxOk 6 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_85 :
    b6s2_00_evBoxOk 6 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_86 :
    b6s2_00_evBoxOk 6 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_87 :
    b6s2_00_evBoxOk 6 ⟨2321, 2329, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_88 :
    b6s2_00_evBoxOk 6 ⟨2329, 2337, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_89 :
    b6s2_00_evBoxOk 6 ⟨2337, 2345, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_90 :
    b6s2_00_evBoxOk 6 ⟨2345, 2353, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_91 :
    b6s2_00_evBoxOk 6 ⟨2353, 2361, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_92 :
    b6s2_00_evBoxOk 6 ⟨2361, 2369, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_93 :
    b6s2_00_evBoxOk 6 ⟨2369, 2377, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_94 :
    b6s2_00_evBoxOk 6 ⟨2377, 2385, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_95 :
    b6s2_00_evBoxOk 6 ⟨2385, 2393, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_96 :
    b6s2_00_evBoxOk 6 ⟨2393, 2401, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_97 :
    b6s2_00_evBoxOk 6 ⟨2401, 2409, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_98 :
    b6s2_00_evBoxOk 6 ⟨2409, 2417, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_99 :
    b6s2_00_evBoxOk 6 ⟨2417, 2425, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_100 :
    b6s2_00_evBoxOk 6 ⟨2425, 2433, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_101 :
    b6s2_00_evBoxOk 6 ⟨2433, 2441, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_102 :
    b6s2_00_evBoxOk 6 ⟨2441, 2449, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_103 :
    b6s2_00_evBoxOk 6 ⟨2449, 2457, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_104 :
    b6s2_00_evBoxOk 6 ⟨2457, 2465, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_105 :
    b6s2_00_evBoxOk 6 ⟨2465, 2473, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_106 :
    b6s2_00_evBoxOk 6 ⟨2473, 2481, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_107 :
    b6s2_00_evBoxOk 6 ⟨2481, 2489, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_108 :
    b6s2_00_evBoxOk 6 ⟨2489, 2497, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_109 :
    b6s2_00_evBoxOk 6 ⟨2497, 2505, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_110 :
    b6s2_00_evBoxOk 6 ⟨2505, 2513, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_111 :
    b6s2_00_evBoxOk 6 ⟨2513, 2521, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_112 :
    b6s2_00_evBoxOk 6 ⟨2521, 2529, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_113 :
    b6s2_00_evBoxOk 6 ⟨2529, 2537, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_114 :
    b6s2_00_evBoxOk 6 ⟨2537, 2545, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_115 :
    b6s2_00_evBoxOk 6 ⟨2545, 2553, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_116 :
    b6s2_00_evBoxOk 6 ⟨2553, 2561, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_117 :
    b6s2_00_evBoxOk 6 ⟨2561, 2569, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_118 :
    b6s2_00_evBoxOk 6 ⟨2569, 2577, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_119 :
    b6s2_00_evBoxOk 6 ⟨2577, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_120 :
    b6s2_00_evBoxOk 6 ⟨2581, 2585, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_121 :
    b6s2_00_evBoxOk 6 ⟨2585, 2589, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_122 :
    b6s2_00_evBoxOk 6 ⟨2589, 2593, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_123 :
    b6s2_00_evBoxOk 6 ⟨2593, 2597, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_124 :
    b6s2_00_evBoxOk 6 ⟨2597, 2601, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_125 :
    b6s2_00_evBoxOk 6 ⟨2601, 2605, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_126 :
    b6s2_00_evBoxOk 6 ⟨2605, 2609, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_127 :
    b6s2_00_evBoxOk 6 ⟨2609, 2613, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_128 :
    b6s2_00_evBoxOk 6 ⟨2613, 2617, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_129 :
    b6s2_00_evBoxOk 6 ⟨2617, 2621, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_130 :
    b6s2_00_evBoxOk 6 ⟨2621, 2625, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_131 :
    b6s2_00_evBoxOk 6 ⟨2625, 2629, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_132 :
    b6s2_00_evBoxOk 6 ⟨2629, 2633, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_133 :
    b6s2_00_evBoxOk 6 ⟨2633, 2637, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_134 :
    b6s2_00_evBoxOk 6 ⟨2637, 2641, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_135 :
    b6s2_00_evBoxOk 6 ⟨2641, 2645, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_136 :
    b6s2_00_evBoxOk 6 ⟨2645, 2649, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_137 :
    b6s2_00_evBoxOk 6 ⟨2649, 2653, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_138 :
    b6s2_00_evBoxOk 6 ⟨2653, 2657, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_139 :
    b6s2_00_evBoxOk 6 ⟨2657, 2661, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_140 :
    b6s2_00_evBoxOk 6 ⟨2661, 2665, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_141 :
    b6s2_00_evBoxOk 6 ⟨2665, 2669, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_142 :
    b6s2_00_evBoxOk 6 ⟨2669, 2673, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_143 :
    b6s2_00_evBoxOk 6 ⟨2673, 2677, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_144 :
    b6s2_00_evBoxOk 6 ⟨2677, 2681, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_145 :
    b6s2_00_evBoxOk 6 ⟨2681, 2685, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_146 :
    b6s2_00_evBoxOk 6 ⟨2685, 2689, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_147 :
    b6s2_00_evBoxOk 6 ⟨2689, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_148 :
    b6s2_00_evBoxOk 6 ⟨2693, 2697, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_149 :
    b6s2_00_evBoxOk 6 ⟨2697, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_150 :
    b6s2_00_evBoxOk 6 ⟨2701, 2705, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_151 :
    b6s2_00_evBoxOk 6 ⟨2705, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_152 :
    b6s2_00_evBoxOk 6 ⟨2709, 2713, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_153 :
    b6s2_00_evBoxOk 6 ⟨2713, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_154 :
    b6s2_00_evBoxOk 6 ⟨2717, 2721, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_155 :
    b6s2_00_evBoxOk 6 ⟨2721, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_156 :
    b6s2_00_evBoxOk 6 ⟨2725, 2729, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_157 :
    b6s2_00_evBoxOk 6 ⟨2729, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_158 :
    b6s2_00_evBoxOk 6 ⟨2733, 2741, 256, 19, 9, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_159 :
    b6s2_00_evBoxOk 6 ⟨2741, 2749, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_160 :
    b6s2_00_evBoxOk 6 ⟨2749, 2757, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_161 :
    b6s2_00_evBoxOk 6 ⟨2757, 2765, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_162 :
    b6s2_00_evBoxOk 6 ⟨2765, 2773, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_163 :
    b6s2_00_evBoxOk 6 ⟨2773, 2781, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_164 :
    b6s2_00_evBoxOk 6 ⟨2781, 2789, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_165 :
    b6s2_00_evBoxOk 6 ⟨2789, 2797, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_166 :
    b6s2_00_evBoxOk 6 ⟨2797, 2805, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_167 :
    b6s2_00_evBoxOk 6 ⟨2805, 2813, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_168 :
    b6s2_00_evBoxOk 6 ⟨2813, 2821, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_169 :
    b6s2_00_evBoxOk 6 ⟨2821, 2829, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_170 :
    b6s2_00_evBoxOk 6 ⟨2829, 2837, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_171 :
    b6s2_00_evBoxOk 6 ⟨2837, 2845, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_172 :
    b6s2_00_evBoxOk 6 ⟨2845, 2853, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_173 :
    b6s2_00_evBoxOk 6 ⟨2853, 2861, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_174 :
    b6s2_00_evBoxOk 6 ⟨2861, 2869, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_175 :
    b6s2_00_evBoxOk 6 ⟨2869, 2877, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_176 :
    b6s2_00_evBoxOk 6 ⟨2877, 2885, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_177 :
    b6s2_00_evBoxOk 6 ⟨2885, 2893, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_178 :
    b6s2_00_evBoxOk 6 ⟨2893, 2909, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_179 :
    b6s2_00_evBoxOk 6 ⟨2909, 2925, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_180 :
    b6s2_00_evBoxOk 6 ⟨2925, 2941, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_181 :
    b6s2_00_evBoxOk 6 ⟨2941, 2957, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_182 :
    b6s2_00_evBoxOk 6 ⟨2957, 2973, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_183 :
    b6s2_00_evBoxOk 6 ⟨2973, 2989, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_184 :
    b6s2_00_evBoxOk 6 ⟨2989, 3005, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_185 :
    b6s2_00_evBoxOk 6 ⟨3005, 3021, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_186 :
    b6s2_00_evBoxOk 6 ⟨3021, 3037, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_187 :
    b6s2_00_evBoxOk 6 ⟨3037, 3053, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_188 :
    b6s2_00_evBoxOk 6 ⟨3053, 3069, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_189 :
    b6s2_00_evBoxOk 6 ⟨3069, 3085, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_190 :
    b6s2_00_evBoxOk 6 ⟨3085, 3101, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_191 :
    b6s2_00_evBoxOk 6 ⟨3101, 3117, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_192 :
    b6s2_00_evBoxOk 6 ⟨3117, 3133, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_193 :
    b6s2_00_evBoxOk 6 ⟨3133, 3149, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_194 :
    b6s2_00_evBoxOk 6 ⟨3149, 3165, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_195 :
    b6s2_00_evBoxOk 6 ⟨3165, 3181, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_196 :
    b6s2_00_evBoxOk 6 ⟨3181, 3197, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_197 :
    b6s2_00_evBoxOk 6 ⟨3197, 3213, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_198 :
    b6s2_00_evBoxOk 6 ⟨3213, 3229, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_199 :
    b6s2_00_evBoxOk 6 ⟨3229, 3245, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_200 :
    b6s2_00_evBoxOk 6 ⟨3245, 3261, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_201 :
    b6s2_00_evBoxOk 6 ⟨3261, 3277, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_202 :
    b6s2_00_evBoxOk 6 ⟨3277, 3309, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_203 :
    b6s2_00_evBoxOk 6 ⟨3309, 3341, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_204 :
    b6s2_00_evBoxOk 6 ⟨3341, 3373, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_205 :
    b6s2_00_evBoxOk 6 ⟨3373, 3405, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_206 :
    b6s2_00_evBoxOk 6 ⟨3405, 3437, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_207 :
    b6s2_00_evBoxOk 6 ⟨3437, 3469, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_208 :
    b6s2_00_evBoxOk 6 ⟨3469, 3501, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_209 :
    b6s2_00_evBoxOk 6 ⟨3501, 3533, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_210 :
    b6s2_00_evBoxOk 6 ⟨3533, 3565, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_211 :
    b6s2_00_evBoxOk 6 ⟨3565, 3597, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_212 :
    b6s2_00_evBoxOk 6 ⟨3597, 3629, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_213 :
    b6s2_00_evBoxOk 6 ⟨3629, 3661, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_214 :
    b6s2_00_evBoxOk 6 ⟨3661, 3693, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_215 :
    b6s2_00_evBoxOk 6 ⟨3693, 3725, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_216 :
    b6s2_00_evBoxOk 6 ⟨3725, 3757, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_217 :
    b6s2_00_evBoxOk 6 ⟨3757, 3789, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_218 :
    b6s2_00_evBoxOk 6 ⟨3789, 3821, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_219 :
    b6s2_00_evBoxOk 6 ⟨3821, 3853, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_220 :
    b6s2_00_evBoxOk 6 ⟨3853, 3885, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_221 :
    b6s2_00_evBoxOk 6 ⟨3885, 3917, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_222 :
    b6s2_00_evBoxOk 6 ⟨3917, 3949, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_223 :
    b6s2_00_evBoxOk 6 ⟨3949, 3981, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_224 :
    b6s2_00_evBoxOk 6 ⟨3981, 4013, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_225 :
    b6s2_00_evBoxOk 6 ⟨4013, 4077, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_226 :
    b6s2_00_evBoxOk 6 ⟨4077, 4141, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_227 :
    b6s2_00_evBoxOk 6 ⟨4141, 4205, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_228 :
    b6s2_00_evBoxOk 6 ⟨4205, 4269, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_229 :
    b6s2_00_evBoxOk 6 ⟨4269, 4333, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_230 :
    b6s2_00_evBoxOk 6 ⟨4333, 4397, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_231 :
    b6s2_00_evBoxOk 6 ⟨4397, 4461, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_232 :
    b6s2_00_evBoxOk 6 ⟨4461, 4525, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_233 :
    b6s2_00_evBoxOk 6 ⟨4525, 4589, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_234 :
    b6s2_00_evBoxOk 6 ⟨4589, 4653, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_235 :
    b6s2_00_evBoxOk 6 ⟨4653, 4717, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_236 :
    b6s2_00_evBoxOk 6 ⟨4717, 4781, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_237 :
    b6s2_00_evBoxOk 6 ⟨4781, 4845, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_238 :
    b6s2_00_evBoxOk 6 ⟨4845, 4909, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_239 :
    b6s2_00_evBoxOk 6 ⟨4909, 4973, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_240 :
    b6s2_00_evBoxOk 6 ⟨4973, 5037, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_241 :
    b6s2_00_evBoxOk 6 ⟨5037, 5101, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_242 :
    b6s2_00_evBoxOk 6 ⟨5101, 5165, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_243 :
    b6s2_00_evBoxOk 6 ⟨5165, 5293, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_244 :
    b6s2_00_evBoxOk 6 ⟨5293, 5421, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_245 :
    b6s2_00_evBoxOk 6 ⟨5421, 5549, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_246 :
    b6s2_00_evBoxOk 6 ⟨5549, 5677, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_247 :
    b6s2_00_evBoxOk 6 ⟨5677, 5805, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_248 :
    b6s2_00_evBoxOk 6 ⟨5805, 5933, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_249 :
    b6s2_00_evBoxOk 6 ⟨5933, 6061, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_250 :
    b6s2_00_evBoxOk 6 ⟨6061, 6189, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_251 :
    b6s2_00_evBoxOk 6 ⟨6189, 6317, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_252 :
    b6s2_00_evBoxOk 6 ⟨6317, 6445, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_253 :
    b6s2_00_evBoxOk 6 ⟨6445, 6573, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_254 :
    b6s2_00_evBoxOk 6 ⟨6573, 6701, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_255 :
    b6s2_00_evBoxOk 6 ⟨6701, 6829, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_256 :
    b6s2_00_evBoxOk 6 ⟨6829, 6957, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_257 :
    b6s2_00_evBoxOk 6 ⟨6957, 7085, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_258 :
    b6s2_00_evBoxOk 6 ⟨7085, 7213, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_259 :
    b6s2_00_evBoxOk 6 ⟨7213, 7341, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_260 :
    b6s2_00_evBoxOk 6 ⟨7341, 7469, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_261 :
    b6s2_00_evBoxOk 6 ⟨7469, 7725, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_262 :
    b6s2_00_evBoxOk 6 ⟨7725, 7981, 256, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_263 :
    b6s2_00_evBoxOk 6 ⟨7981, 8237, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_264 :
    b6s2_00_evBoxOk 6 ⟨8237, 8493, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_265 :
    b6s2_00_evBoxOk 6 ⟨8493, 8749, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_266 :
    b6s2_00_evBoxOk 6 ⟨8749, 9005, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_267 :
    b6s2_00_evBoxOk 6 ⟨9005, 9261, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_268 :
    b6s2_00_evBoxOk 6 ⟨9261, 9517, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_269 :
    b6s2_00_evBoxOk 6 ⟨9517, 9773, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_270 :
    b6s2_00_evBoxOk 6 ⟨9773, 10029, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_271 :
    b6s2_00_evBoxOk 6 ⟨10029, 10285, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_272 :
    b6s2_00_evBoxOk 6 ⟨10285, 10541, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_273 :
    b6s2_00_evBoxOk 6 ⟨10541, 10797, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_274 :
    b6s2_00_evBoxOk 6 ⟨10797, 11053, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_275 :
    b6s2_00_evBoxOk 6 ⟨11053, 11309, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_276 :
    b6s2_00_evBoxOk 6 ⟨11309, 11565, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_277 :
    b6s2_00_evBoxOk 6 ⟨11565, 11821, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_278 :
    b6s2_00_evBoxOk 6 ⟨11821, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6s2_00_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_m11 b6s2_00_m12 b6s2_00_m22
      b6s2_00_m11Col b6s2_00_m12Col b6s2_00_m22Col
      b6s2_00_hsI b6s2_00_hσI b6s2_00_heI
      6 48 1
      2153 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_m11 b6s2_00_m12 b6s2_00_m22
      b6s2_00_m11Col b6s2_00_m12Col b6s2_00_m22Col
      b6s2_00_hsI b6s2_00_hσI b6s2_00_heI
      6 48 1
      7 1 (b6s2_00_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_59 <|
  hr
private theorem b6s2_00_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_m11 b6s2_00_m12 b6s2_00_m22
      b6s2_00_m11Col b6s2_00_m12Col b6s2_00_m22Col
      b6s2_00_hsI b6s2_00_hσI b6s2_00_heI
      6 48 1
      2581 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_m11 b6s2_00_m12 b6s2_00_m22
      b6s2_00_m11Col b6s2_00_m12Col b6s2_00_m22Col
      b6s2_00_hsI b6s2_00_hσI b6s2_00_heI
      6 48 1
      2153 256 (b6s2_00_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_119 <|
  hr
private theorem b6s2_00_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_m11 b6s2_00_m12 b6s2_00_m22
      b6s2_00_m11Col b6s2_00_m12Col b6s2_00_m22Col
      b6s2_00_hsI b6s2_00_hσI b6s2_00_heI
      6 48 1
      2925 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_m11 b6s2_00_m12 b6s2_00_m22
      b6s2_00_m11Col b6s2_00_m12Col b6s2_00_m22Col
      b6s2_00_hsI b6s2_00_hσI b6s2_00_heI
      6 48 1
      2581 256 (b6s2_00_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_179 <|
  hr
private theorem b6s2_00_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_m11 b6s2_00_m12 b6s2_00_m22
      b6s2_00_m11Col b6s2_00_m12Col b6s2_00_m22Col
      b6s2_00_hsI b6s2_00_hσI b6s2_00_heI
      6 48 1
      4973 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_m11 b6s2_00_m12 b6s2_00_m22
      b6s2_00_m11Col b6s2_00_m12Col b6s2_00_m22Col
      b6s2_00_hsI b6s2_00_hσI b6s2_00_heI
      6 48 1
      2925 256 (b6s2_00_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_239 <|
  hr
private theorem b6s2_00_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_m11 b6s2_00_m12 b6s2_00_m22
      b6s2_00_m11Col b6s2_00_m12Col b6s2_00_m22Col
      b6s2_00_hsI b6s2_00_hσI b6s2_00_heI
      6 48 1
      4973 256 b6s2_00_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_00_ev6_278 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6s2_00_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_00_m11 b6s2_00_m12 b6s2_00_m22
      b6s2_00_m11Col b6s2_00_m12Col b6s2_00_m22Col
      b6s2_00_hsI b6s2_00_hσI b6s2_00_heI
      6 48 1
      7 1 b6s2_00_ev6_boxes = true :=
  b6s2_00_ev6_ok_s0 <|
  b6s2_00_ev6_ok_s1 <|
  b6s2_00_ev6_ok_s2 <|
  b6s2_00_ev6_ok_s3 <|
  b6s2_00_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
