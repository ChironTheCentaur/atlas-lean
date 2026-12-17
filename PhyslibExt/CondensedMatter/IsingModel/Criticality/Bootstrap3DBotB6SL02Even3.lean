/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL02Core

/-!
# Mixed Even Chunk 3 for `[0.51805,0.5184]x[1.3965,1.39675]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6sl_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_02_ev6_0 :
    b6sl_02_evBoxOk 6 ⟨1792, 1793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_1 :
    b6sl_02_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_2 :
    b6sl_02_evBoxOk 6 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_3 :
    b6sl_02_evBoxOk 6 ⟨1797, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_4 :
    b6sl_02_evBoxOk 6 ⟨1799, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_5 :
    b6sl_02_evBoxOk 6 ⟨1801, 1805, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_6 :
    b6sl_02_evBoxOk 6 ⟨1805, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_7 :
    b6sl_02_evBoxOk 6 ⟨1809, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_8 :
    b6sl_02_evBoxOk 6 ⟨1813, 1817, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_9 :
    b6sl_02_evBoxOk 6 ⟨1817, 1821, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_10 :
    b6sl_02_evBoxOk 6 ⟨1821, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_11 :
    b6sl_02_evBoxOk 6 ⟨1825, 1829, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_12 :
    b6sl_02_evBoxOk 6 ⟨1829, 1833, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_13 :
    b6sl_02_evBoxOk 6 ⟨1833, 1837, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_14 :
    b6sl_02_evBoxOk 6 ⟨1837, 1841, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_15 :
    b6sl_02_evBoxOk 6 ⟨1841, 1845, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_16 :
    b6sl_02_evBoxOk 6 ⟨1845, 1849, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_17 :
    b6sl_02_evBoxOk 6 ⟨1849, 1853, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_18 :
    b6sl_02_evBoxOk 6 ⟨1853, 1857, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_19 :
    b6sl_02_evBoxOk 6 ⟨1857, 1861, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_20 :
    b6sl_02_evBoxOk 6 ⟨1861, 1865, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_21 :
    b6sl_02_evBoxOk 6 ⟨1865, 1869, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_22 :
    b6sl_02_evBoxOk 6 ⟨1869, 1873, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_23 :
    b6sl_02_evBoxOk 6 ⟨1873, 1877, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_24 :
    b6sl_02_evBoxOk 6 ⟨1877, 1881, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_25 :
    b6sl_02_evBoxOk 6 ⟨1881, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_26 :
    b6sl_02_evBoxOk 6 ⟨1889, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_27 :
    b6sl_02_evBoxOk 6 ⟨1897, 1905, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_28 :
    b6sl_02_evBoxOk 6 ⟨1905, 1913, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_29 :
    b6sl_02_evBoxOk 6 ⟨1913, 1921, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_30 :
    b6sl_02_evBoxOk 6 ⟨1921, 1929, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_31 :
    b6sl_02_evBoxOk 6 ⟨1929, 1937, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_32 :
    b6sl_02_evBoxOk 6 ⟨1937, 1945, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_33 :
    b6sl_02_evBoxOk 6 ⟨1945, 1953, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_34 :
    b6sl_02_evBoxOk 6 ⟨1953, 1961, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_35 :
    b6sl_02_evBoxOk 6 ⟨1961, 1969, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_36 :
    b6sl_02_evBoxOk 6 ⟨1969, 1977, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_37 :
    b6sl_02_evBoxOk 6 ⟨1977, 1985, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_38 :
    b6sl_02_evBoxOk 6 ⟨1985, 1993, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_39 :
    b6sl_02_evBoxOk 6 ⟨1993, 2001, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_40 :
    b6sl_02_evBoxOk 6 ⟨2001, 2009, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_41 :
    b6sl_02_evBoxOk 6 ⟨2009, 2017, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_42 :
    b6sl_02_evBoxOk 6 ⟨2017, 2025, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_43 :
    b6sl_02_evBoxOk 6 ⟨2025, 2033, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_44 :
    b6sl_02_evBoxOk 6 ⟨2033, 2041, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_45 :
    b6sl_02_evBoxOk 6 ⟨2041, 2049, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_46 :
    b6sl_02_evBoxOk 6 ⟨2049, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_47 :
    b6sl_02_evBoxOk 6 ⟨2057, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_48 :
    b6sl_02_evBoxOk 6 ⟨2065, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_49 :
    b6sl_02_evBoxOk 6 ⟨2073, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_50 :
    b6sl_02_evBoxOk 6 ⟨2081, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_51 :
    b6sl_02_evBoxOk 6 ⟨2089, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_52 :
    b6sl_02_evBoxOk 6 ⟨2097, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_53 :
    b6sl_02_evBoxOk 6 ⟨2105, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_54 :
    b6sl_02_evBoxOk 6 ⟨2113, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_55 :
    b6sl_02_evBoxOk 6 ⟨2121, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_56 :
    b6sl_02_evBoxOk 6 ⟨2129, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_57 :
    b6sl_02_evBoxOk 6 ⟨2137, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_58 :
    b6sl_02_evBoxOk 6 ⟨2145, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_59 :
    b6sl_02_evBoxOk 6 ⟨2153, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_60 :
    b6sl_02_evBoxOk 6 ⟨2161, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_61 :
    b6sl_02_evBoxOk 6 ⟨2169, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_62 :
    b6sl_02_evBoxOk 6 ⟨2177, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_63 :
    b6sl_02_evBoxOk 6 ⟨2185, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_64 :
    b6sl_02_evBoxOk 6 ⟨2193, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_65 :
    b6sl_02_evBoxOk 6 ⟨2201, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_66 :
    b6sl_02_evBoxOk 6 ⟨2209, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_67 :
    b6sl_02_evBoxOk 6 ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_68 :
    b6sl_02_evBoxOk 6 ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_69 :
    b6sl_02_evBoxOk 6 ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_70 :
    b6sl_02_evBoxOk 6 ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_71 :
    b6sl_02_evBoxOk 6 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_72 :
    b6sl_02_evBoxOk 6 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_73 :
    b6sl_02_evBoxOk 6 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_74 :
    b6sl_02_evBoxOk 6 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_75 :
    b6sl_02_evBoxOk 6 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_76 :
    b6sl_02_evBoxOk 6 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_77 :
    b6sl_02_evBoxOk 6 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_78 :
    b6sl_02_evBoxOk 6 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_79 :
    b6sl_02_evBoxOk 6 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_80 :
    b6sl_02_evBoxOk 6 ⟨2321, 2329, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_81 :
    b6sl_02_evBoxOk 6 ⟨2329, 2337, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_82 :
    b6sl_02_evBoxOk 6 ⟨2337, 2345, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_83 :
    b6sl_02_evBoxOk 6 ⟨2345, 2353, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_84 :
    b6sl_02_evBoxOk 6 ⟨2353, 2361, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_85 :
    b6sl_02_evBoxOk 6 ⟨2361, 2369, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_86 :
    b6sl_02_evBoxOk 6 ⟨2369, 2377, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_87 :
    b6sl_02_evBoxOk 6 ⟨2377, 2385, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_88 :
    b6sl_02_evBoxOk 6 ⟨2385, 2393, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_89 :
    b6sl_02_evBoxOk 6 ⟨2393, 2401, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_90 :
    b6sl_02_evBoxOk 6 ⟨2401, 2409, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_91 :
    b6sl_02_evBoxOk 6 ⟨2409, 2417, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_92 :
    b6sl_02_evBoxOk 6 ⟨2417, 2425, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_93 :
    b6sl_02_evBoxOk 6 ⟨2425, 2433, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_94 :
    b6sl_02_evBoxOk 6 ⟨2433, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_95 :
    b6sl_02_evBoxOk 6 ⟨2437, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_96 :
    b6sl_02_evBoxOk 6 ⟨2441, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_97 :
    b6sl_02_evBoxOk 6 ⟨2445, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_98 :
    b6sl_02_evBoxOk 6 ⟨2449, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_99 :
    b6sl_02_evBoxOk 6 ⟨2453, 2457, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_100 :
    b6sl_02_evBoxOk 6 ⟨2457, 2461, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_101 :
    b6sl_02_evBoxOk 6 ⟨2461, 2465, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_102 :
    b6sl_02_evBoxOk 6 ⟨2465, 2469, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_103 :
    b6sl_02_evBoxOk 6 ⟨2469, 2473, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_104 :
    b6sl_02_evBoxOk 6 ⟨2473, 2477, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_105 :
    b6sl_02_evBoxOk 6 ⟨2477, 2481, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_106 :
    b6sl_02_evBoxOk 6 ⟨2481, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_107 :
    b6sl_02_evBoxOk 6 ⟨2485, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_108 :
    b6sl_02_evBoxOk 6 ⟨2489, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_109 :
    b6sl_02_evBoxOk 6 ⟨2493, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_110 :
    b6sl_02_evBoxOk 6 ⟨2497, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_111 :
    b6sl_02_evBoxOk 6 ⟨2501, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_112 :
    b6sl_02_evBoxOk 6 ⟨2505, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_113 :
    b6sl_02_evBoxOk 6 ⟨2509, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_114 :
    b6sl_02_evBoxOk 6 ⟨2513, 2517, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_115 :
    b6sl_02_evBoxOk 6 ⟨2517, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_116 :
    b6sl_02_evBoxOk 6 ⟨2519, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_117 :
    b6sl_02_evBoxOk 6 ⟨2521, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_118 :
    b6sl_02_evBoxOk 6 ⟨2523, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_119 :
    b6sl_02_evBoxOk 6 ⟨2525, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_120 :
    b6sl_02_evBoxOk 6 ⟨2527, 2529, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_121 :
    b6sl_02_evBoxOk 6 ⟨2529, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_122 :
    b6sl_02_evBoxOk 6 ⟨2531, 2533, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_123 :
    b6sl_02_evBoxOk 6 ⟨2533, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_124 :
    b6sl_02_evBoxOk 6 ⟨2535, 2537, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_125 :
    b6sl_02_evBoxOk 6 ⟨2537, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_126 :
    b6sl_02_evBoxOk 6 ⟨2539, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_127 :
    b6sl_02_evBoxOk 6 ⟨2541, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_128 :
    b6sl_02_evBoxOk 6 ⟨2543, 2545, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_129 :
    b6sl_02_evBoxOk 6 ⟨2545, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_130 :
    b6sl_02_evBoxOk 6 ⟨2547, 2549, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_131 :
    b6sl_02_evBoxOk 6 ⟨2549, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_132 :
    b6sl_02_evBoxOk 6 ⟨2551, 2553, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_133 :
    b6sl_02_evBoxOk 6 ⟨2553, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_134 :
    b6sl_02_evBoxOk 6 ⟨2555, 2557, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_135 :
    b6sl_02_evBoxOk 6 ⟨2557, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_136 :
    b6sl_02_evBoxOk 6 ⟨2559, 2561, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_137 :
    b6sl_02_evBoxOk 6 ⟨2561, 2563, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_138 :
    b6sl_02_evBoxOk 6 ⟨2563, 2565, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_139 :
    b6sl_02_evBoxOk 6 ⟨2565, 2567, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_140 :
    b6sl_02_evBoxOk 6 ⟨2567, 2569, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_141 :
    b6sl_02_evBoxOk 6 ⟨2569, 2571, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_142 :
    b6sl_02_evBoxOk 6 ⟨2571, 2573, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_143 :
    b6sl_02_evBoxOk 6 ⟨2573, 2575, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_144 :
    b6sl_02_evBoxOk 6 ⟨2575, 2577, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_145 :
    b6sl_02_evBoxOk 6 ⟨2577, 2581, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_146 :
    b6sl_02_evBoxOk 6 ⟨2581, 2585, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_147 :
    b6sl_02_evBoxOk 6 ⟨2585, 2589, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_148 :
    b6sl_02_evBoxOk 6 ⟨2589, 2593, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_149 :
    b6sl_02_evBoxOk 6 ⟨2593, 2597, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_150 :
    b6sl_02_evBoxOk 6 ⟨2597, 2601, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_151 :
    b6sl_02_evBoxOk 6 ⟨2601, 2605, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_152 :
    b6sl_02_evBoxOk 6 ⟨2605, 2609, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_153 :
    b6sl_02_evBoxOk 6 ⟨2609, 2613, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_154 :
    b6sl_02_evBoxOk 6 ⟨2613, 2617, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_155 :
    b6sl_02_evBoxOk 6 ⟨2617, 2621, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_156 :
    b6sl_02_evBoxOk 6 ⟨2621, 2625, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_157 :
    b6sl_02_evBoxOk 6 ⟨2625, 2629, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_158 :
    b6sl_02_evBoxOk 6 ⟨2629, 2633, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_159 :
    b6sl_02_evBoxOk 6 ⟨2633, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_160 :
    b6sl_02_evBoxOk 6 ⟨2637, 2641, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_161 :
    b6sl_02_evBoxOk 6 ⟨2641, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_162 :
    b6sl_02_evBoxOk 6 ⟨2645, 2649, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_163 :
    b6sl_02_evBoxOk 6 ⟨2649, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_164 :
    b6sl_02_evBoxOk 6 ⟨2653, 2657, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_165 :
    b6sl_02_evBoxOk 6 ⟨2657, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_166 :
    b6sl_02_evBoxOk 6 ⟨2661, 2665, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_167 :
    b6sl_02_evBoxOk 6 ⟨2665, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_168 :
    b6sl_02_evBoxOk 6 ⟨2669, 2677, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_169 :
    b6sl_02_evBoxOk 6 ⟨2677, 2685, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_170 :
    b6sl_02_evBoxOk 6 ⟨2685, 2693, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_171 :
    b6sl_02_evBoxOk 6 ⟨2693, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_172 :
    b6sl_02_evBoxOk 6 ⟨2701, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_173 :
    b6sl_02_evBoxOk 6 ⟨2709, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_174 :
    b6sl_02_evBoxOk 6 ⟨2717, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_175 :
    b6sl_02_evBoxOk 6 ⟨2725, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_176 :
    b6sl_02_evBoxOk 6 ⟨2733, 2741, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_177 :
    b6sl_02_evBoxOk 6 ⟨2741, 2749, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_178 :
    b6sl_02_evBoxOk 6 ⟨2749, 2757, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_179 :
    b6sl_02_evBoxOk 6 ⟨2757, 2765, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_180 :
    b6sl_02_evBoxOk 6 ⟨2765, 2773, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_181 :
    b6sl_02_evBoxOk 6 ⟨2773, 2781, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_182 :
    b6sl_02_evBoxOk 6 ⟨2781, 2789, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_183 :
    b6sl_02_evBoxOk 6 ⟨2789, 2797, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_184 :
    b6sl_02_evBoxOk 6 ⟨2797, 2805, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_185 :
    b6sl_02_evBoxOk 6 ⟨2805, 2813, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_186 :
    b6sl_02_evBoxOk 6 ⟨2813, 2821, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_187 :
    b6sl_02_evBoxOk 6 ⟨2821, 2829, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_188 :
    b6sl_02_evBoxOk 6 ⟨2829, 2837, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_189 :
    b6sl_02_evBoxOk 6 ⟨2837, 2845, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_190 :
    b6sl_02_evBoxOk 6 ⟨2845, 2853, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_191 :
    b6sl_02_evBoxOk 6 ⟨2853, 2861, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_192 :
    b6sl_02_evBoxOk 6 ⟨2861, 2869, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_193 :
    b6sl_02_evBoxOk 6 ⟨2869, 2877, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_194 :
    b6sl_02_evBoxOk 6 ⟨2877, 2885, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_195 :
    b6sl_02_evBoxOk 6 ⟨2885, 2893, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_196 :
    b6sl_02_evBoxOk 6 ⟨2893, 2901, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_197 :
    b6sl_02_evBoxOk 6 ⟨2901, 2909, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_198 :
    b6sl_02_evBoxOk 6 ⟨2909, 2925, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_199 :
    b6sl_02_evBoxOk 6 ⟨2925, 2941, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_200 :
    b6sl_02_evBoxOk 6 ⟨2941, 2957, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_201 :
    b6sl_02_evBoxOk 6 ⟨2957, 2973, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_202 :
    b6sl_02_evBoxOk 6 ⟨2973, 2989, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_203 :
    b6sl_02_evBoxOk 6 ⟨2989, 3005, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_204 :
    b6sl_02_evBoxOk 6 ⟨3005, 3021, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_205 :
    b6sl_02_evBoxOk 6 ⟨3021, 3037, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_206 :
    b6sl_02_evBoxOk 6 ⟨3037, 3053, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_207 :
    b6sl_02_evBoxOk 6 ⟨3053, 3069, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_208 :
    b6sl_02_evBoxOk 6 ⟨3069, 3085, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_209 :
    b6sl_02_evBoxOk 6 ⟨3085, 3101, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_210 :
    b6sl_02_evBoxOk 6 ⟨3101, 3117, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_211 :
    b6sl_02_evBoxOk 6 ⟨3117, 3133, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_212 :
    b6sl_02_evBoxOk 6 ⟨3133, 3149, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_213 :
    b6sl_02_evBoxOk 6 ⟨3149, 3165, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_214 :
    b6sl_02_evBoxOk 6 ⟨3165, 3181, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_215 :
    b6sl_02_evBoxOk 6 ⟨3181, 3197, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_216 :
    b6sl_02_evBoxOk 6 ⟨3197, 3213, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_217 :
    b6sl_02_evBoxOk 6 ⟨3213, 3229, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_218 :
    b6sl_02_evBoxOk 6 ⟨3229, 3245, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_219 :
    b6sl_02_evBoxOk 6 ⟨3245, 3261, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_220 :
    b6sl_02_evBoxOk 6 ⟨3261, 3277, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_221 :
    b6sl_02_evBoxOk 6 ⟨3277, 3293, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_222 :
    b6sl_02_evBoxOk 6 ⟨3293, 3309, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_223 :
    b6sl_02_evBoxOk 6 ⟨3309, 3325, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_224 :
    b6sl_02_evBoxOk 6 ⟨3325, 3341, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_225 :
    b6sl_02_evBoxOk 6 ⟨3341, 3357, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_226 :
    b6sl_02_evBoxOk 6 ⟨3357, 3373, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_227 :
    b6sl_02_evBoxOk 6 ⟨3373, 3389, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_228 :
    b6sl_02_evBoxOk 6 ⟨3389, 3405, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_229 :
    b6sl_02_evBoxOk 6 ⟨3405, 3437, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_230 :
    b6sl_02_evBoxOk 6 ⟨3437, 3469, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_231 :
    b6sl_02_evBoxOk 6 ⟨3469, 3501, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_232 :
    b6sl_02_evBoxOk 6 ⟨3501, 3533, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_233 :
    b6sl_02_evBoxOk 6 ⟨3533, 3565, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_234 :
    b6sl_02_evBoxOk 6 ⟨3565, 3597, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_235 :
    b6sl_02_evBoxOk 6 ⟨3597, 3629, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_236 :
    b6sl_02_evBoxOk 6 ⟨3629, 3661, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_237 :
    b6sl_02_evBoxOk 6 ⟨3661, 3693, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_238 :
    b6sl_02_evBoxOk 6 ⟨3693, 3725, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_239 :
    b6sl_02_evBoxOk 6 ⟨3725, 3757, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_240 :
    b6sl_02_evBoxOk 6 ⟨3757, 3789, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_241 :
    b6sl_02_evBoxOk 6 ⟨3789, 3821, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_242 :
    b6sl_02_evBoxOk 6 ⟨3821, 3853, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_243 :
    b6sl_02_evBoxOk 6 ⟨3853, 3885, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_244 :
    b6sl_02_evBoxOk 6 ⟨3885, 3917, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_245 :
    b6sl_02_evBoxOk 6 ⟨3917, 3949, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_246 :
    b6sl_02_evBoxOk 6 ⟨3949, 3981, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_247 :
    b6sl_02_evBoxOk 6 ⟨3981, 4013, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_248 :
    b6sl_02_evBoxOk 6 ⟨4013, 4045, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_249 :
    b6sl_02_evBoxOk 6 ⟨4045, 4077, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_250 :
    b6sl_02_evBoxOk 6 ⟨4077, 4109, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_251 :
    b6sl_02_evBoxOk 6 ⟨4109, 4141, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_252 :
    b6sl_02_evBoxOk 6 ⟨4141, 4173, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_253 :
    b6sl_02_evBoxOk 6 ⟨4173, 4237, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_254 :
    b6sl_02_evBoxOk 6 ⟨4237, 4301, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_255 :
    b6sl_02_evBoxOk 6 ⟨4301, 4365, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_256 :
    b6sl_02_evBoxOk 6 ⟨4365, 4429, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_257 :
    b6sl_02_evBoxOk 6 ⟨4429, 4493, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_258 :
    b6sl_02_evBoxOk 6 ⟨4493, 4557, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_259 :
    b6sl_02_evBoxOk 6 ⟨4557, 4621, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_260 :
    b6sl_02_evBoxOk 6 ⟨4621, 4685, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_261 :
    b6sl_02_evBoxOk 6 ⟨4685, 4749, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_262 :
    b6sl_02_evBoxOk 6 ⟨4749, 4813, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_263 :
    b6sl_02_evBoxOk 6 ⟨4813, 4877, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_264 :
    b6sl_02_evBoxOk 6 ⟨4877, 4941, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_265 :
    b6sl_02_evBoxOk 6 ⟨4941, 5005, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_266 :
    b6sl_02_evBoxOk 6 ⟨5005, 5069, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_267 :
    b6sl_02_evBoxOk 6 ⟨5069, 5133, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_268 :
    b6sl_02_evBoxOk 6 ⟨5133, 5197, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_269 :
    b6sl_02_evBoxOk 6 ⟨5197, 5261, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_270 :
    b6sl_02_evBoxOk 6 ⟨5261, 5325, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_271 :
    b6sl_02_evBoxOk 6 ⟨5325, 5389, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_272 :
    b6sl_02_evBoxOk 6 ⟨5389, 5453, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_273 :
    b6sl_02_evBoxOk 6 ⟨5453, 5517, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_274 :
    b6sl_02_evBoxOk 6 ⟨5517, 5581, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_275 :
    b6sl_02_evBoxOk 6 ⟨5581, 5709, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_276 :
    b6sl_02_evBoxOk 6 ⟨5709, 5837, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_277 :
    b6sl_02_evBoxOk 6 ⟨5837, 5965, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_278 :
    b6sl_02_evBoxOk 6 ⟨5965, 6093, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_279 :
    b6sl_02_evBoxOk 6 ⟨6093, 6221, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_280 :
    b6sl_02_evBoxOk 6 ⟨6221, 6349, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_281 :
    b6sl_02_evBoxOk 6 ⟨6349, 6477, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_282 :
    b6sl_02_evBoxOk 6 ⟨6477, 6605, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_283 :
    b6sl_02_evBoxOk 6 ⟨6605, 6733, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_284 :
    b6sl_02_evBoxOk 6 ⟨6733, 6861, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_285 :
    b6sl_02_evBoxOk 6 ⟨6861, 6989, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_286 :
    b6sl_02_evBoxOk 6 ⟨6989, 7117, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_287 :
    b6sl_02_evBoxOk 6 ⟨7117, 7245, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_288 :
    b6sl_02_evBoxOk 6 ⟨7245, 7373, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_289 :
    b6sl_02_evBoxOk 6 ⟨7373, 7501, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_290 :
    b6sl_02_evBoxOk 6 ⟨7501, 7629, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_291 :
    b6sl_02_evBoxOk 6 ⟨7629, 7757, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_292 :
    b6sl_02_evBoxOk 6 ⟨7757, 7885, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_293 :
    b6sl_02_evBoxOk 6 ⟨7885, 8013, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_294 :
    b6sl_02_evBoxOk 6 ⟨8013, 8141, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_295 :
    b6sl_02_evBoxOk 6 ⟨8141, 8269, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_296 :
    b6sl_02_evBoxOk 6 ⟨8269, 8397, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_297 :
    b6sl_02_evBoxOk 6 ⟨8397, 8525, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_298 :
    b6sl_02_evBoxOk 6 ⟨8525, 8781, 256, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_299 :
    b6sl_02_evBoxOk 6 ⟨8781, 9037, 256, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_300 :
    b6sl_02_evBoxOk 6 ⟨9037, 9293, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_301 :
    b6sl_02_evBoxOk 6 ⟨9293, 9549, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_302 :
    b6sl_02_evBoxOk 6 ⟨9549, 9805, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_303 :
    b6sl_02_evBoxOk 6 ⟨9805, 10061, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_304 :
    b6sl_02_evBoxOk 6 ⟨10061, 10317, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_305 :
    b6sl_02_evBoxOk 6 ⟨10317, 10573, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_306 :
    b6sl_02_evBoxOk 6 ⟨10573, 10829, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_307 :
    b6sl_02_evBoxOk 6 ⟨10829, 11085, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_308 :
    b6sl_02_evBoxOk 6 ⟨11085, 11341, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_309 :
    b6sl_02_evBoxOk 6 ⟨11341, 11597, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_310 :
    b6sl_02_evBoxOk 6 ⟨11597, 11853, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_311 :
    b6sl_02_evBoxOk 6 ⟨23706, 24141, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_312 :
    b6sl_02_evBoxOk 6 ⟨24141, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sl_02_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      2161 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      7 1 (b6sl_02_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_59 <|
  hr
private theorem b6sl_02_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      2527 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      2161 256 (b6sl_02_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_119 <|
  hr
private theorem b6sl_02_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      2765 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      2527 256 (b6sl_02_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_179 <|
  hr
private theorem b6sl_02_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      3757 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      2765 256 (b6sl_02_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_239 <|
  hr
private theorem b6sl_02_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      9037 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      3757 256 (b6sl_02_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_299 <|
  hr
private theorem b6sl_02_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      9037 256 b6sl_02_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sl_02_ev6_312 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6sl_02_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_m11 b6sl_02_m12 b6sl_02_m22
      b6sl_02_m11Col b6sl_02_m12Col b6sl_02_m22Col
      b6sl_02_hsI b6sl_02_hσI b6sl_02_heI
      6 48 1
      7 1 b6sl_02_ev6_boxes = true :=
  b6sl_02_ev6_ok_s0 <|
  b6sl_02_ev6_ok_s1 <|
  b6sl_02_ev6_ok_s2 <|
  b6sl_02_ev6_ok_s3 <|
  b6sl_02_ev6_ok_s4 <|
  b6sl_02_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
