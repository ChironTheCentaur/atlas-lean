/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL03Core

/-!
# Mixed Even Chunk 3 for `[0.51805,0.5184]x[1.39675,1.397]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6sl_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_03_ev6_0 :
    b6sl_03_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_1 :
    b6sl_03_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_2 :
    b6sl_03_evBoxOk 6 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_3 :
    b6sl_03_evBoxOk 6 ⟨1797, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_4 :
    b6sl_03_evBoxOk 6 ⟨1799, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_5 :
    b6sl_03_evBoxOk 6 ⟨1801, 1805, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_6 :
    b6sl_03_evBoxOk 6 ⟨1805, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_7 :
    b6sl_03_evBoxOk 6 ⟨1809, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_8 :
    b6sl_03_evBoxOk 6 ⟨1813, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_9 :
    b6sl_03_evBoxOk 6 ⟨1817, 1821, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_10 :
    b6sl_03_evBoxOk 6 ⟨1821, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_11 :
    b6sl_03_evBoxOk 6 ⟨1825, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_12 :
    b6sl_03_evBoxOk 6 ⟨1829, 1833, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_13 :
    b6sl_03_evBoxOk 6 ⟨1833, 1837, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_14 :
    b6sl_03_evBoxOk 6 ⟨1837, 1841, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_15 :
    b6sl_03_evBoxOk 6 ⟨1841, 1845, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_16 :
    b6sl_03_evBoxOk 6 ⟨1845, 1849, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_17 :
    b6sl_03_evBoxOk 6 ⟨1849, 1853, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_18 :
    b6sl_03_evBoxOk 6 ⟨1853, 1857, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_19 :
    b6sl_03_evBoxOk 6 ⟨1857, 1861, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_20 :
    b6sl_03_evBoxOk 6 ⟨1861, 1865, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_21 :
    b6sl_03_evBoxOk 6 ⟨1865, 1869, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_22 :
    b6sl_03_evBoxOk 6 ⟨1869, 1873, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_23 :
    b6sl_03_evBoxOk 6 ⟨1873, 1877, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_24 :
    b6sl_03_evBoxOk 6 ⟨1877, 1881, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_25 :
    b6sl_03_evBoxOk 6 ⟨1881, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_26 :
    b6sl_03_evBoxOk 6 ⟨1889, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_27 :
    b6sl_03_evBoxOk 6 ⟨1897, 1905, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_28 :
    b6sl_03_evBoxOk 6 ⟨1905, 1913, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_29 :
    b6sl_03_evBoxOk 6 ⟨1913, 1921, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_30 :
    b6sl_03_evBoxOk 6 ⟨1921, 1929, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_31 :
    b6sl_03_evBoxOk 6 ⟨1929, 1937, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_32 :
    b6sl_03_evBoxOk 6 ⟨1937, 1945, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_33 :
    b6sl_03_evBoxOk 6 ⟨1945, 1953, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_34 :
    b6sl_03_evBoxOk 6 ⟨1953, 1961, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_35 :
    b6sl_03_evBoxOk 6 ⟨1961, 1969, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_36 :
    b6sl_03_evBoxOk 6 ⟨1969, 1977, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_37 :
    b6sl_03_evBoxOk 6 ⟨1977, 1985, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_38 :
    b6sl_03_evBoxOk 6 ⟨1985, 1993, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_39 :
    b6sl_03_evBoxOk 6 ⟨1993, 2001, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_40 :
    b6sl_03_evBoxOk 6 ⟨2001, 2009, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_41 :
    b6sl_03_evBoxOk 6 ⟨2009, 2017, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_42 :
    b6sl_03_evBoxOk 6 ⟨2017, 2025, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_43 :
    b6sl_03_evBoxOk 6 ⟨2025, 2033, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_44 :
    b6sl_03_evBoxOk 6 ⟨2033, 2041, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_45 :
    b6sl_03_evBoxOk 6 ⟨2041, 2049, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_46 :
    b6sl_03_evBoxOk 6 ⟨2049, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_47 :
    b6sl_03_evBoxOk 6 ⟨2057, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_48 :
    b6sl_03_evBoxOk 6 ⟨2065, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_49 :
    b6sl_03_evBoxOk 6 ⟨2073, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_50 :
    b6sl_03_evBoxOk 6 ⟨2081, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_51 :
    b6sl_03_evBoxOk 6 ⟨2089, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_52 :
    b6sl_03_evBoxOk 6 ⟨2097, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_53 :
    b6sl_03_evBoxOk 6 ⟨2105, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_54 :
    b6sl_03_evBoxOk 6 ⟨2113, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_55 :
    b6sl_03_evBoxOk 6 ⟨2121, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_56 :
    b6sl_03_evBoxOk 6 ⟨2129, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_57 :
    b6sl_03_evBoxOk 6 ⟨2137, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_58 :
    b6sl_03_evBoxOk 6 ⟨2145, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_59 :
    b6sl_03_evBoxOk 6 ⟨2153, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_60 :
    b6sl_03_evBoxOk 6 ⟨2161, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_61 :
    b6sl_03_evBoxOk 6 ⟨2169, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_62 :
    b6sl_03_evBoxOk 6 ⟨2177, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_63 :
    b6sl_03_evBoxOk 6 ⟨2185, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_64 :
    b6sl_03_evBoxOk 6 ⟨2193, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_65 :
    b6sl_03_evBoxOk 6 ⟨2201, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_66 :
    b6sl_03_evBoxOk 6 ⟨2209, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_67 :
    b6sl_03_evBoxOk 6 ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_68 :
    b6sl_03_evBoxOk 6 ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_69 :
    b6sl_03_evBoxOk 6 ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_70 :
    b6sl_03_evBoxOk 6 ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_71 :
    b6sl_03_evBoxOk 6 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_72 :
    b6sl_03_evBoxOk 6 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_73 :
    b6sl_03_evBoxOk 6 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_74 :
    b6sl_03_evBoxOk 6 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_75 :
    b6sl_03_evBoxOk 6 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_76 :
    b6sl_03_evBoxOk 6 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_77 :
    b6sl_03_evBoxOk 6 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_78 :
    b6sl_03_evBoxOk 6 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_79 :
    b6sl_03_evBoxOk 6 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_80 :
    b6sl_03_evBoxOk 6 ⟨2321, 2329, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_81 :
    b6sl_03_evBoxOk 6 ⟨2329, 2337, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_82 :
    b6sl_03_evBoxOk 6 ⟨2337, 2345, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_83 :
    b6sl_03_evBoxOk 6 ⟨2345, 2353, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_84 :
    b6sl_03_evBoxOk 6 ⟨2353, 2361, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_85 :
    b6sl_03_evBoxOk 6 ⟨2361, 2369, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_86 :
    b6sl_03_evBoxOk 6 ⟨2369, 2377, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_87 :
    b6sl_03_evBoxOk 6 ⟨2377, 2385, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_88 :
    b6sl_03_evBoxOk 6 ⟨2385, 2393, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_89 :
    b6sl_03_evBoxOk 6 ⟨2393, 2401, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_90 :
    b6sl_03_evBoxOk 6 ⟨2401, 2409, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_91 :
    b6sl_03_evBoxOk 6 ⟨2409, 2417, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_92 :
    b6sl_03_evBoxOk 6 ⟨2417, 2425, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_93 :
    b6sl_03_evBoxOk 6 ⟨2425, 2433, 256, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_94 :
    b6sl_03_evBoxOk 6 ⟨2433, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_95 :
    b6sl_03_evBoxOk 6 ⟨2437, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_96 :
    b6sl_03_evBoxOk 6 ⟨2441, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_97 :
    b6sl_03_evBoxOk 6 ⟨2445, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_98 :
    b6sl_03_evBoxOk 6 ⟨2449, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_99 :
    b6sl_03_evBoxOk 6 ⟨2453, 2457, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_100 :
    b6sl_03_evBoxOk 6 ⟨2457, 2461, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_101 :
    b6sl_03_evBoxOk 6 ⟨2461, 2465, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_102 :
    b6sl_03_evBoxOk 6 ⟨2465, 2469, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_103 :
    b6sl_03_evBoxOk 6 ⟨2469, 2473, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_104 :
    b6sl_03_evBoxOk 6 ⟨2473, 2477, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_105 :
    b6sl_03_evBoxOk 6 ⟨2477, 2481, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_106 :
    b6sl_03_evBoxOk 6 ⟨2481, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_107 :
    b6sl_03_evBoxOk 6 ⟨2485, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_108 :
    b6sl_03_evBoxOk 6 ⟨2489, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_109 :
    b6sl_03_evBoxOk 6 ⟨2493, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_110 :
    b6sl_03_evBoxOk 6 ⟨2497, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_111 :
    b6sl_03_evBoxOk 6 ⟨2501, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_112 :
    b6sl_03_evBoxOk 6 ⟨2505, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_113 :
    b6sl_03_evBoxOk 6 ⟨2509, 2513, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_114 :
    b6sl_03_evBoxOk 6 ⟨2513, 2517, 256, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_115 :
    b6sl_03_evBoxOk 6 ⟨2517, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_116 :
    b6sl_03_evBoxOk 6 ⟨2519, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_117 :
    b6sl_03_evBoxOk 6 ⟨2521, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_118 :
    b6sl_03_evBoxOk 6 ⟨2523, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_119 :
    b6sl_03_evBoxOk 6 ⟨2525, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_120 :
    b6sl_03_evBoxOk 6 ⟨2527, 2529, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_121 :
    b6sl_03_evBoxOk 6 ⟨2529, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_122 :
    b6sl_03_evBoxOk 6 ⟨2531, 2533, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_123 :
    b6sl_03_evBoxOk 6 ⟨2533, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_124 :
    b6sl_03_evBoxOk 6 ⟨2535, 2537, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_125 :
    b6sl_03_evBoxOk 6 ⟨2537, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_126 :
    b6sl_03_evBoxOk 6 ⟨2539, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_127 :
    b6sl_03_evBoxOk 6 ⟨2541, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_128 :
    b6sl_03_evBoxOk 6 ⟨2543, 2545, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_129 :
    b6sl_03_evBoxOk 6 ⟨2545, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_130 :
    b6sl_03_evBoxOk 6 ⟨2547, 2549, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_131 :
    b6sl_03_evBoxOk 6 ⟨2549, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_132 :
    b6sl_03_evBoxOk 6 ⟨2551, 2553, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_133 :
    b6sl_03_evBoxOk 6 ⟨2553, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_134 :
    b6sl_03_evBoxOk 6 ⟨2555, 2557, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_135 :
    b6sl_03_evBoxOk 6 ⟨2557, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_136 :
    b6sl_03_evBoxOk 6 ⟨2559, 2561, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_137 :
    b6sl_03_evBoxOk 6 ⟨2561, 2563, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_138 :
    b6sl_03_evBoxOk 6 ⟨2563, 2565, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_139 :
    b6sl_03_evBoxOk 6 ⟨2565, 2567, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_140 :
    b6sl_03_evBoxOk 6 ⟨2567, 2569, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_141 :
    b6sl_03_evBoxOk 6 ⟨2569, 2571, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_142 :
    b6sl_03_evBoxOk 6 ⟨2571, 2573, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_143 :
    b6sl_03_evBoxOk 6 ⟨2573, 2575, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_144 :
    b6sl_03_evBoxOk 6 ⟨2575, 2577, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_145 :
    b6sl_03_evBoxOk 6 ⟨2577, 2579, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_146 :
    b6sl_03_evBoxOk 6 ⟨2579, 2583, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_147 :
    b6sl_03_evBoxOk 6 ⟨2583, 2587, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_148 :
    b6sl_03_evBoxOk 6 ⟨2587, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_149 :
    b6sl_03_evBoxOk 6 ⟨2591, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_150 :
    b6sl_03_evBoxOk 6 ⟨2595, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_151 :
    b6sl_03_evBoxOk 6 ⟨2599, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_152 :
    b6sl_03_evBoxOk 6 ⟨2603, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_153 :
    b6sl_03_evBoxOk 6 ⟨2607, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_154 :
    b6sl_03_evBoxOk 6 ⟨2611, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_155 :
    b6sl_03_evBoxOk 6 ⟨2615, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_156 :
    b6sl_03_evBoxOk 6 ⟨2619, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_157 :
    b6sl_03_evBoxOk 6 ⟨2623, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_158 :
    b6sl_03_evBoxOk 6 ⟨2627, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_159 :
    b6sl_03_evBoxOk 6 ⟨2631, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_160 :
    b6sl_03_evBoxOk 6 ⟨2635, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_161 :
    b6sl_03_evBoxOk 6 ⟨2639, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_162 :
    b6sl_03_evBoxOk 6 ⟨2643, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_163 :
    b6sl_03_evBoxOk 6 ⟨2647, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_164 :
    b6sl_03_evBoxOk 6 ⟨2651, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_165 :
    b6sl_03_evBoxOk 6 ⟨2655, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_166 :
    b6sl_03_evBoxOk 6 ⟨2659, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_167 :
    b6sl_03_evBoxOk 6 ⟨2663, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_168 :
    b6sl_03_evBoxOk 6 ⟨2667, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_169 :
    b6sl_03_evBoxOk 6 ⟨2671, 2679, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_170 :
    b6sl_03_evBoxOk 6 ⟨2679, 2687, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_171 :
    b6sl_03_evBoxOk 6 ⟨2687, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_172 :
    b6sl_03_evBoxOk 6 ⟨2695, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_173 :
    b6sl_03_evBoxOk 6 ⟨2703, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_174 :
    b6sl_03_evBoxOk 6 ⟨2711, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_175 :
    b6sl_03_evBoxOk 6 ⟨2719, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_176 :
    b6sl_03_evBoxOk 6 ⟨2727, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_177 :
    b6sl_03_evBoxOk 6 ⟨2735, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_178 :
    b6sl_03_evBoxOk 6 ⟨2743, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_179 :
    b6sl_03_evBoxOk 6 ⟨2751, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_180 :
    b6sl_03_evBoxOk 6 ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_181 :
    b6sl_03_evBoxOk 6 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_182 :
    b6sl_03_evBoxOk 6 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_183 :
    b6sl_03_evBoxOk 6 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_184 :
    b6sl_03_evBoxOk 6 ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_185 :
    b6sl_03_evBoxOk 6 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_186 :
    b6sl_03_evBoxOk 6 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_187 :
    b6sl_03_evBoxOk 6 ⟨2815, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_188 :
    b6sl_03_evBoxOk 6 ⟨2823, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_189 :
    b6sl_03_evBoxOk 6 ⟨2831, 2839, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_190 :
    b6sl_03_evBoxOk 6 ⟨2839, 2847, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_191 :
    b6sl_03_evBoxOk 6 ⟨2847, 2855, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_192 :
    b6sl_03_evBoxOk 6 ⟨2855, 2863, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_193 :
    b6sl_03_evBoxOk 6 ⟨2863, 2871, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_194 :
    b6sl_03_evBoxOk 6 ⟨2871, 2879, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_195 :
    b6sl_03_evBoxOk 6 ⟨2879, 2887, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_196 :
    b6sl_03_evBoxOk 6 ⟨2887, 2895, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_197 :
    b6sl_03_evBoxOk 6 ⟨2895, 2903, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_198 :
    b6sl_03_evBoxOk 6 ⟨2903, 2911, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_199 :
    b6sl_03_evBoxOk 6 ⟨2911, 2927, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_200 :
    b6sl_03_evBoxOk 6 ⟨2927, 2943, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_201 :
    b6sl_03_evBoxOk 6 ⟨2943, 2959, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_202 :
    b6sl_03_evBoxOk 6 ⟨2959, 2975, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_203 :
    b6sl_03_evBoxOk 6 ⟨2975, 2991, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_204 :
    b6sl_03_evBoxOk 6 ⟨2991, 3007, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_205 :
    b6sl_03_evBoxOk 6 ⟨3007, 3023, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_206 :
    b6sl_03_evBoxOk 6 ⟨3023, 3039, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_207 :
    b6sl_03_evBoxOk 6 ⟨3039, 3055, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_208 :
    b6sl_03_evBoxOk 6 ⟨3055, 3071, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_209 :
    b6sl_03_evBoxOk 6 ⟨3071, 3087, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_210 :
    b6sl_03_evBoxOk 6 ⟨3087, 3103, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_211 :
    b6sl_03_evBoxOk 6 ⟨3103, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_212 :
    b6sl_03_evBoxOk 6 ⟨3119, 3135, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_213 :
    b6sl_03_evBoxOk 6 ⟨3135, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_214 :
    b6sl_03_evBoxOk 6 ⟨3151, 3167, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_215 :
    b6sl_03_evBoxOk 6 ⟨3167, 3183, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_216 :
    b6sl_03_evBoxOk 6 ⟨3183, 3199, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_217 :
    b6sl_03_evBoxOk 6 ⟨3199, 3215, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_218 :
    b6sl_03_evBoxOk 6 ⟨3215, 3231, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_219 :
    b6sl_03_evBoxOk 6 ⟨3231, 3247, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_220 :
    b6sl_03_evBoxOk 6 ⟨3247, 3263, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_221 :
    b6sl_03_evBoxOk 6 ⟨3263, 3279, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_222 :
    b6sl_03_evBoxOk 6 ⟨3279, 3295, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_223 :
    b6sl_03_evBoxOk 6 ⟨3295, 3311, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_224 :
    b6sl_03_evBoxOk 6 ⟨3311, 3327, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_225 :
    b6sl_03_evBoxOk 6 ⟨3327, 3343, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_226 :
    b6sl_03_evBoxOk 6 ⟨3343, 3359, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_227 :
    b6sl_03_evBoxOk 6 ⟨3359, 3375, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_228 :
    b6sl_03_evBoxOk 6 ⟨3375, 3391, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_229 :
    b6sl_03_evBoxOk 6 ⟨3391, 3407, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_230 :
    b6sl_03_evBoxOk 6 ⟨3407, 3439, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_231 :
    b6sl_03_evBoxOk 6 ⟨3439, 3471, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_232 :
    b6sl_03_evBoxOk 6 ⟨3471, 3503, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_233 :
    b6sl_03_evBoxOk 6 ⟨3503, 3535, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_234 :
    b6sl_03_evBoxOk 6 ⟨3535, 3567, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_235 :
    b6sl_03_evBoxOk 6 ⟨3567, 3599, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_236 :
    b6sl_03_evBoxOk 6 ⟨3599, 3631, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_237 :
    b6sl_03_evBoxOk 6 ⟨3631, 3663, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_238 :
    b6sl_03_evBoxOk 6 ⟨3663, 3695, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_239 :
    b6sl_03_evBoxOk 6 ⟨3695, 3727, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_240 :
    b6sl_03_evBoxOk 6 ⟨3727, 3759, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_241 :
    b6sl_03_evBoxOk 6 ⟨3759, 3791, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_242 :
    b6sl_03_evBoxOk 6 ⟨3791, 3823, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_243 :
    b6sl_03_evBoxOk 6 ⟨3823, 3855, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_244 :
    b6sl_03_evBoxOk 6 ⟨3855, 3887, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_245 :
    b6sl_03_evBoxOk 6 ⟨3887, 3919, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_246 :
    b6sl_03_evBoxOk 6 ⟨3919, 3951, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_247 :
    b6sl_03_evBoxOk 6 ⟨3951, 3983, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_248 :
    b6sl_03_evBoxOk 6 ⟨3983, 4015, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_249 :
    b6sl_03_evBoxOk 6 ⟨4015, 4047, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_250 :
    b6sl_03_evBoxOk 6 ⟨4047, 4079, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_251 :
    b6sl_03_evBoxOk 6 ⟨4079, 4111, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_252 :
    b6sl_03_evBoxOk 6 ⟨4111, 4143, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_253 :
    b6sl_03_evBoxOk 6 ⟨4143, 4175, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_254 :
    b6sl_03_evBoxOk 6 ⟨4175, 4239, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_255 :
    b6sl_03_evBoxOk 6 ⟨4239, 4303, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_256 :
    b6sl_03_evBoxOk 6 ⟨4303, 4367, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_257 :
    b6sl_03_evBoxOk 6 ⟨4367, 4431, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_258 :
    b6sl_03_evBoxOk 6 ⟨4431, 4495, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_259 :
    b6sl_03_evBoxOk 6 ⟨4495, 4559, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_260 :
    b6sl_03_evBoxOk 6 ⟨4559, 4623, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_261 :
    b6sl_03_evBoxOk 6 ⟨4623, 4687, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_262 :
    b6sl_03_evBoxOk 6 ⟨4687, 4751, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_263 :
    b6sl_03_evBoxOk 6 ⟨4751, 4815, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_264 :
    b6sl_03_evBoxOk 6 ⟨4815, 4879, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_265 :
    b6sl_03_evBoxOk 6 ⟨4879, 4943, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_266 :
    b6sl_03_evBoxOk 6 ⟨4943, 5007, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_267 :
    b6sl_03_evBoxOk 6 ⟨5007, 5071, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_268 :
    b6sl_03_evBoxOk 6 ⟨5071, 5135, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_269 :
    b6sl_03_evBoxOk 6 ⟨5135, 5199, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_270 :
    b6sl_03_evBoxOk 6 ⟨5199, 5263, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_271 :
    b6sl_03_evBoxOk 6 ⟨5263, 5327, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_272 :
    b6sl_03_evBoxOk 6 ⟨5327, 5391, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_273 :
    b6sl_03_evBoxOk 6 ⟨5391, 5455, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_274 :
    b6sl_03_evBoxOk 6 ⟨5455, 5519, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_275 :
    b6sl_03_evBoxOk 6 ⟨5519, 5583, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_276 :
    b6sl_03_evBoxOk 6 ⟨5583, 5711, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_277 :
    b6sl_03_evBoxOk 6 ⟨5711, 5839, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_278 :
    b6sl_03_evBoxOk 6 ⟨5839, 5967, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_279 :
    b6sl_03_evBoxOk 6 ⟨5967, 6095, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_280 :
    b6sl_03_evBoxOk 6 ⟨6095, 6223, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_281 :
    b6sl_03_evBoxOk 6 ⟨6223, 6351, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_282 :
    b6sl_03_evBoxOk 6 ⟨6351, 6479, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_283 :
    b6sl_03_evBoxOk 6 ⟨6479, 6607, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_284 :
    b6sl_03_evBoxOk 6 ⟨6607, 6735, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_285 :
    b6sl_03_evBoxOk 6 ⟨6735, 6863, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_286 :
    b6sl_03_evBoxOk 6 ⟨6863, 6991, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_287 :
    b6sl_03_evBoxOk 6 ⟨6991, 7119, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_288 :
    b6sl_03_evBoxOk 6 ⟨7119, 7247, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_289 :
    b6sl_03_evBoxOk 6 ⟨7247, 7375, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_290 :
    b6sl_03_evBoxOk 6 ⟨7375, 7503, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_291 :
    b6sl_03_evBoxOk 6 ⟨7503, 7631, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_292 :
    b6sl_03_evBoxOk 6 ⟨7631, 7759, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_293 :
    b6sl_03_evBoxOk 6 ⟨7759, 7887, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_294 :
    b6sl_03_evBoxOk 6 ⟨7887, 8015, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_295 :
    b6sl_03_evBoxOk 6 ⟨8015, 8143, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_296 :
    b6sl_03_evBoxOk 6 ⟨8143, 8271, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_297 :
    b6sl_03_evBoxOk 6 ⟨8271, 8399, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_298 :
    b6sl_03_evBoxOk 6 ⟨8399, 8527, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_299 :
    b6sl_03_evBoxOk 6 ⟨8527, 8783, 256, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_300 :
    b6sl_03_evBoxOk 6 ⟨8783, 9039, 256, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_301 :
    b6sl_03_evBoxOk 6 ⟨9039, 9295, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_302 :
    b6sl_03_evBoxOk 6 ⟨9295, 9551, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_303 :
    b6sl_03_evBoxOk 6 ⟨9551, 9807, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_304 :
    b6sl_03_evBoxOk 6 ⟨9807, 10063, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_305 :
    b6sl_03_evBoxOk 6 ⟨10063, 10319, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_306 :
    b6sl_03_evBoxOk 6 ⟨10319, 10575, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_307 :
    b6sl_03_evBoxOk 6 ⟨10575, 10831, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_308 :
    b6sl_03_evBoxOk 6 ⟨10831, 11087, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_309 :
    b6sl_03_evBoxOk 6 ⟨11087, 11343, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_310 :
    b6sl_03_evBoxOk 6 ⟨11343, 11599, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_311 :
    b6sl_03_evBoxOk 6 ⟨11599, 11855, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_312 :
    b6sl_03_evBoxOk 6 ⟨23710, 24143, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_313 :
    b6sl_03_evBoxOk 6 ⟨24143, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_03_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      2161 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      7 1 (b6sl_03_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_59 <|
  hr
private theorem b6sl_03_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      2527 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      2161 256 (b6sl_03_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_119 <|
  hr
private theorem b6sl_03_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      2759 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      2527 256 (b6sl_03_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_179 <|
  hr
private theorem b6sl_03_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      3727 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      2759 256 (b6sl_03_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_239 <|
  hr
private theorem b6sl_03_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      8783 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      3727 256 (b6sl_03_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_299 <|
  hr
private theorem b6sl_03_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      8783 256 b6sl_03_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_03_ev6_313 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6sl_03_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_m11 b6sl_03_m12 b6sl_03_m22
      b6sl_03_m11Col b6sl_03_m12Col b6sl_03_m22Col
      b6sl_03_hsI b6sl_03_hσI b6sl_03_heI
      6 48 1
      7 1 b6sl_03_ev6_boxes = true :=
  b6sl_03_ev6_ok_s0 <|
  b6sl_03_ev6_ok_s1 <|
  b6sl_03_ev6_ok_s2 <|
  b6sl_03_ev6_ok_s3 <|
  b6sl_03_ev6_ok_s4 <|
  b6sl_03_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
