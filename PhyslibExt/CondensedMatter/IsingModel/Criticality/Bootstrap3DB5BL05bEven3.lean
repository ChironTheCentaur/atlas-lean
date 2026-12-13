/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL05bCore

/-!
# Mixed Even Chunk 3 for `[0.51805,0.5184]x[1.384437,1.385375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b5bl_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_05b_ev6_0 :
    b5bl_05b_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_1 :
    b5bl_05b_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_2 :
    b5bl_05b_evBoxOk 6 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_3 :
    b5bl_05b_evBoxOk 6 ⟨1797, 1801, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_4 :
    b5bl_05b_evBoxOk 6 ⟨1801, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_5 :
    b5bl_05b_evBoxOk 6 ⟨1805, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_6 :
    b5bl_05b_evBoxOk 6 ⟨1809, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_7 :
    b5bl_05b_evBoxOk 6 ⟨1813, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_8 :
    b5bl_05b_evBoxOk 6 ⟨1817, 1821, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_9 :
    b5bl_05b_evBoxOk 6 ⟨1821, 1825, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_10 :
    b5bl_05b_evBoxOk 6 ⟨1825, 1829, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_11 :
    b5bl_05b_evBoxOk 6 ⟨1829, 1833, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_12 :
    b5bl_05b_evBoxOk 6 ⟨1833, 1837, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_13 :
    b5bl_05b_evBoxOk 6 ⟨1837, 1841, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_14 :
    b5bl_05b_evBoxOk 6 ⟨1841, 1845, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_15 :
    b5bl_05b_evBoxOk 6 ⟨1845, 1849, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_16 :
    b5bl_05b_evBoxOk 6 ⟨1849, 1853, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_17 :
    b5bl_05b_evBoxOk 6 ⟨1853, 1857, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_18 :
    b5bl_05b_evBoxOk 6 ⟨1857, 1861, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_19 :
    b5bl_05b_evBoxOk 6 ⟨1861, 1865, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_20 :
    b5bl_05b_evBoxOk 6 ⟨1865, 1869, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_21 :
    b5bl_05b_evBoxOk 6 ⟨1869, 1873, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_22 :
    b5bl_05b_evBoxOk 6 ⟨1873, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_23 :
    b5bl_05b_evBoxOk 6 ⟨1881, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_24 :
    b5bl_05b_evBoxOk 6 ⟨1889, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_25 :
    b5bl_05b_evBoxOk 6 ⟨1897, 1905, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_26 :
    b5bl_05b_evBoxOk 6 ⟨1905, 1913, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_27 :
    b5bl_05b_evBoxOk 6 ⟨1913, 1921, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_28 :
    b5bl_05b_evBoxOk 6 ⟨1921, 1929, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_29 :
    b5bl_05b_evBoxOk 6 ⟨1929, 1937, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_30 :
    b5bl_05b_evBoxOk 6 ⟨1937, 1945, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_31 :
    b5bl_05b_evBoxOk 6 ⟨1945, 1953, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_32 :
    b5bl_05b_evBoxOk 6 ⟨1953, 1961, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_33 :
    b5bl_05b_evBoxOk 6 ⟨1961, 1969, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_34 :
    b5bl_05b_evBoxOk 6 ⟨1969, 1977, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_35 :
    b5bl_05b_evBoxOk 6 ⟨1977, 1985, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_36 :
    b5bl_05b_evBoxOk 6 ⟨1985, 1993, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_37 :
    b5bl_05b_evBoxOk 6 ⟨1993, 2001, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_38 :
    b5bl_05b_evBoxOk 6 ⟨2001, 2009, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_39 :
    b5bl_05b_evBoxOk 6 ⟨2009, 2017, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_40 :
    b5bl_05b_evBoxOk 6 ⟨2017, 2025, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_41 :
    b5bl_05b_evBoxOk 6 ⟨2025, 2033, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_42 :
    b5bl_05b_evBoxOk 6 ⟨2033, 2041, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_43 :
    b5bl_05b_evBoxOk 6 ⟨2041, 2049, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_44 :
    b5bl_05b_evBoxOk 6 ⟨2049, 2057, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_45 :
    b5bl_05b_evBoxOk 6 ⟨2057, 2065, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_46 :
    b5bl_05b_evBoxOk 6 ⟨2065, 2073, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_47 :
    b5bl_05b_evBoxOk 6 ⟨2073, 2081, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_48 :
    b5bl_05b_evBoxOk 6 ⟨2081, 2089, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_49 :
    b5bl_05b_evBoxOk 6 ⟨2089, 2097, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_50 :
    b5bl_05b_evBoxOk 6 ⟨2097, 2105, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_51 :
    b5bl_05b_evBoxOk 6 ⟨2105, 2113, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_52 :
    b5bl_05b_evBoxOk 6 ⟨2113, 2121, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_53 :
    b5bl_05b_evBoxOk 6 ⟨2121, 2129, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_54 :
    b5bl_05b_evBoxOk 6 ⟨2129, 2137, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_55 :
    b5bl_05b_evBoxOk 6 ⟨2137, 2145, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_56 :
    b5bl_05b_evBoxOk 6 ⟨2145, 2153, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_57 :
    b5bl_05b_evBoxOk 6 ⟨2153, 2161, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_58 :
    b5bl_05b_evBoxOk 6 ⟨2161, 2169, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_59 :
    b5bl_05b_evBoxOk 6 ⟨2169, 2177, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_60 :
    b5bl_05b_evBoxOk 6 ⟨2177, 2185, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_61 :
    b5bl_05b_evBoxOk 6 ⟨2185, 2193, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_62 :
    b5bl_05b_evBoxOk 6 ⟨2193, 2201, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_63 :
    b5bl_05b_evBoxOk 6 ⟨2201, 2209, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_64 :
    b5bl_05b_evBoxOk 6 ⟨2209, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_65 :
    b5bl_05b_evBoxOk 6 ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_66 :
    b5bl_05b_evBoxOk 6 ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_67 :
    b5bl_05b_evBoxOk 6 ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_68 :
    b5bl_05b_evBoxOk 6 ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_69 :
    b5bl_05b_evBoxOk 6 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_70 :
    b5bl_05b_evBoxOk 6 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_71 :
    b5bl_05b_evBoxOk 6 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_72 :
    b5bl_05b_evBoxOk 6 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_73 :
    b5bl_05b_evBoxOk 6 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_74 :
    b5bl_05b_evBoxOk 6 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_75 :
    b5bl_05b_evBoxOk 6 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_76 :
    b5bl_05b_evBoxOk 6 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_77 :
    b5bl_05b_evBoxOk 6 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_78 :
    b5bl_05b_evBoxOk 6 ⟨2321, 2329, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_79 :
    b5bl_05b_evBoxOk 6 ⟨2329, 2337, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_80 :
    b5bl_05b_evBoxOk 6 ⟨2337, 2345, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_81 :
    b5bl_05b_evBoxOk 6 ⟨2345, 2353, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_82 :
    b5bl_05b_evBoxOk 6 ⟨2353, 2361, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_83 :
    b5bl_05b_evBoxOk 6 ⟨2361, 2369, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_84 :
    b5bl_05b_evBoxOk 6 ⟨2369, 2377, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_85 :
    b5bl_05b_evBoxOk 6 ⟨2377, 2385, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_86 :
    b5bl_05b_evBoxOk 6 ⟨2385, 2393, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_87 :
    b5bl_05b_evBoxOk 6 ⟨2393, 2401, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_88 :
    b5bl_05b_evBoxOk 6 ⟨2401, 2409, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_89 :
    b5bl_05b_evBoxOk 6 ⟨2409, 2413, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_90 :
    b5bl_05b_evBoxOk 6 ⟨2413, 2417, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_91 :
    b5bl_05b_evBoxOk 6 ⟨2417, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_92 :
    b5bl_05b_evBoxOk 6 ⟨2421, 2425, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_93 :
    b5bl_05b_evBoxOk 6 ⟨2425, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_94 :
    b5bl_05b_evBoxOk 6 ⟨2429, 2433, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_95 :
    b5bl_05b_evBoxOk 6 ⟨2433, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_96 :
    b5bl_05b_evBoxOk 6 ⟨2437, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_97 :
    b5bl_05b_evBoxOk 6 ⟨2441, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_98 :
    b5bl_05b_evBoxOk 6 ⟨2445, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_99 :
    b5bl_05b_evBoxOk 6 ⟨2449, 2453, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_100 :
    b5bl_05b_evBoxOk 6 ⟨2453, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_101 :
    b5bl_05b_evBoxOk 6 ⟨2457, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_102 :
    b5bl_05b_evBoxOk 6 ⟨2461, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_103 :
    b5bl_05b_evBoxOk 6 ⟨2465, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_104 :
    b5bl_05b_evBoxOk 6 ⟨2469, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_105 :
    b5bl_05b_evBoxOk 6 ⟨2473, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_106 :
    b5bl_05b_evBoxOk 6 ⟨2477, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_107 :
    b5bl_05b_evBoxOk 6 ⟨2481, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_108 :
    b5bl_05b_evBoxOk 6 ⟨2485, 2489, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_109 :
    b5bl_05b_evBoxOk 6 ⟨2489, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_110 :
    b5bl_05b_evBoxOk 6 ⟨2491, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_111 :
    b5bl_05b_evBoxOk 6 ⟨2493, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_112 :
    b5bl_05b_evBoxOk 6 ⟨2495, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_113 :
    b5bl_05b_evBoxOk 6 ⟨2497, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_114 :
    b5bl_05b_evBoxOk 6 ⟨2499, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_115 :
    b5bl_05b_evBoxOk 6 ⟨2501, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_116 :
    b5bl_05b_evBoxOk 6 ⟨2503, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_117 :
    b5bl_05b_evBoxOk 6 ⟨2505, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_118 :
    b5bl_05b_evBoxOk 6 ⟨2507, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_119 :
    b5bl_05b_evBoxOk 6 ⟨2509, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_120 :
    b5bl_05b_evBoxOk 6 ⟨2511, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_121 :
    b5bl_05b_evBoxOk 6 ⟨2513, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_122 :
    b5bl_05b_evBoxOk 6 ⟨2515, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_123 :
    b5bl_05b_evBoxOk 6 ⟨2517, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_124 :
    b5bl_05b_evBoxOk 6 ⟨2519, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_125 :
    b5bl_05b_evBoxOk 6 ⟨2521, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_126 :
    b5bl_05b_evBoxOk 6 ⟨2523, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_127 :
    b5bl_05b_evBoxOk 6 ⟨2525, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_128 :
    b5bl_05b_evBoxOk 6 ⟨2527, 2529, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_129 :
    b5bl_05b_evBoxOk 6 ⟨2529, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_130 :
    b5bl_05b_evBoxOk 6 ⟨2531, 2535, 256, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_131 :
    b5bl_05b_evBoxOk 6 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_132 :
    b5bl_05b_evBoxOk 6 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_133 :
    b5bl_05b_evBoxOk 6 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_134 :
    b5bl_05b_evBoxOk 6 ⟨2547, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_135 :
    b5bl_05b_evBoxOk 6 ⟨2551, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_136 :
    b5bl_05b_evBoxOk 6 ⟨2555, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_137 :
    b5bl_05b_evBoxOk 6 ⟨2559, 2563, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_138 :
    b5bl_05b_evBoxOk 6 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_139 :
    b5bl_05b_evBoxOk 6 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_140 :
    b5bl_05b_evBoxOk 6 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_141 :
    b5bl_05b_evBoxOk 6 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_142 :
    b5bl_05b_evBoxOk 6 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_143 :
    b5bl_05b_evBoxOk 6 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_144 :
    b5bl_05b_evBoxOk 6 ⟨2587, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_145 :
    b5bl_05b_evBoxOk 6 ⟨2591, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_146 :
    b5bl_05b_evBoxOk 6 ⟨2595, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_147 :
    b5bl_05b_evBoxOk 6 ⟨2599, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_148 :
    b5bl_05b_evBoxOk 6 ⟨2603, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_149 :
    b5bl_05b_evBoxOk 6 ⟨2607, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_150 :
    b5bl_05b_evBoxOk 6 ⟨2611, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_151 :
    b5bl_05b_evBoxOk 6 ⟨2615, 2623, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_152 :
    b5bl_05b_evBoxOk 6 ⟨2623, 2631, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_153 :
    b5bl_05b_evBoxOk 6 ⟨2631, 2639, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_154 :
    b5bl_05b_evBoxOk 6 ⟨2639, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_155 :
    b5bl_05b_evBoxOk 6 ⟨2647, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_156 :
    b5bl_05b_evBoxOk 6 ⟨2655, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_157 :
    b5bl_05b_evBoxOk 6 ⟨2663, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_158 :
    b5bl_05b_evBoxOk 6 ⟨2671, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_159 :
    b5bl_05b_evBoxOk 6 ⟨2679, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_160 :
    b5bl_05b_evBoxOk 6 ⟨2687, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_161 :
    b5bl_05b_evBoxOk 6 ⟨2695, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_162 :
    b5bl_05b_evBoxOk 6 ⟨2703, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_163 :
    b5bl_05b_evBoxOk 6 ⟨2711, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_164 :
    b5bl_05b_evBoxOk 6 ⟨2719, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_165 :
    b5bl_05b_evBoxOk 6 ⟨2727, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_166 :
    b5bl_05b_evBoxOk 6 ⟨2735, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_167 :
    b5bl_05b_evBoxOk 6 ⟨2743, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_168 :
    b5bl_05b_evBoxOk 6 ⟨2751, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_169 :
    b5bl_05b_evBoxOk 6 ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_170 :
    b5bl_05b_evBoxOk 6 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_171 :
    b5bl_05b_evBoxOk 6 ⟨2775, 2783, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_172 :
    b5bl_05b_evBoxOk 6 ⟨2783, 2791, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_173 :
    b5bl_05b_evBoxOk 6 ⟨2791, 2799, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_174 :
    b5bl_05b_evBoxOk 6 ⟨2799, 2807, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_175 :
    b5bl_05b_evBoxOk 6 ⟨2807, 2815, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_176 :
    b5bl_05b_evBoxOk 6 ⟨2815, 2823, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_177 :
    b5bl_05b_evBoxOk 6 ⟨2823, 2831, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_178 :
    b5bl_05b_evBoxOk 6 ⟨2831, 2839, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_179 :
    b5bl_05b_evBoxOk 6 ⟨2839, 2847, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_180 :
    b5bl_05b_evBoxOk 6 ⟨2847, 2863, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_181 :
    b5bl_05b_evBoxOk 6 ⟨2863, 2879, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_182 :
    b5bl_05b_evBoxOk 6 ⟨2879, 2895, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_183 :
    b5bl_05b_evBoxOk 6 ⟨2895, 2911, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_184 :
    b5bl_05b_evBoxOk 6 ⟨2911, 2927, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_185 :
    b5bl_05b_evBoxOk 6 ⟨2927, 2943, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_186 :
    b5bl_05b_evBoxOk 6 ⟨2943, 2959, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_187 :
    b5bl_05b_evBoxOk 6 ⟨2959, 2975, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_188 :
    b5bl_05b_evBoxOk 6 ⟨2975, 2991, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_189 :
    b5bl_05b_evBoxOk 6 ⟨2991, 3007, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_190 :
    b5bl_05b_evBoxOk 6 ⟨3007, 3023, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_191 :
    b5bl_05b_evBoxOk 6 ⟨3023, 3039, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_192 :
    b5bl_05b_evBoxOk 6 ⟨3039, 3055, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_193 :
    b5bl_05b_evBoxOk 6 ⟨3055, 3071, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_194 :
    b5bl_05b_evBoxOk 6 ⟨3071, 3087, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_195 :
    b5bl_05b_evBoxOk 6 ⟨3087, 3103, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_196 :
    b5bl_05b_evBoxOk 6 ⟨3103, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_197 :
    b5bl_05b_evBoxOk 6 ⟨3119, 3135, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_198 :
    b5bl_05b_evBoxOk 6 ⟨3135, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_199 :
    b5bl_05b_evBoxOk 6 ⟨3151, 3167, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_200 :
    b5bl_05b_evBoxOk 6 ⟨3167, 3183, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_201 :
    b5bl_05b_evBoxOk 6 ⟨3183, 3199, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_202 :
    b5bl_05b_evBoxOk 6 ⟨3199, 3215, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_203 :
    b5bl_05b_evBoxOk 6 ⟨3215, 3231, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_204 :
    b5bl_05b_evBoxOk 6 ⟨3231, 3247, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_205 :
    b5bl_05b_evBoxOk 6 ⟨3247, 3263, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_206 :
    b5bl_05b_evBoxOk 6 ⟨3263, 3279, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_207 :
    b5bl_05b_evBoxOk 6 ⟨3279, 3295, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_208 :
    b5bl_05b_evBoxOk 6 ⟨3295, 3311, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_209 :
    b5bl_05b_evBoxOk 6 ⟨3311, 3327, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_210 :
    b5bl_05b_evBoxOk 6 ⟨3327, 3343, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_211 :
    b5bl_05b_evBoxOk 6 ⟨3343, 3359, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_212 :
    b5bl_05b_evBoxOk 6 ⟨3359, 3375, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_213 :
    b5bl_05b_evBoxOk 6 ⟨3375, 3391, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_214 :
    b5bl_05b_evBoxOk 6 ⟨3391, 3407, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_215 :
    b5bl_05b_evBoxOk 6 ⟨3407, 3423, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_216 :
    b5bl_05b_evBoxOk 6 ⟨3423, 3439, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_217 :
    b5bl_05b_evBoxOk 6 ⟨3439, 3455, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_218 :
    b5bl_05b_evBoxOk 6 ⟨3455, 3471, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_219 :
    b5bl_05b_evBoxOk 6 ⟨3471, 3487, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_220 :
    b5bl_05b_evBoxOk 6 ⟨3487, 3519, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_221 :
    b5bl_05b_evBoxOk 6 ⟨3519, 3551, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_222 :
    b5bl_05b_evBoxOk 6 ⟨3551, 3583, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_223 :
    b5bl_05b_evBoxOk 6 ⟨3583, 3615, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_224 :
    b5bl_05b_evBoxOk 6 ⟨3615, 3647, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_225 :
    b5bl_05b_evBoxOk 6 ⟨3647, 3679, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_226 :
    b5bl_05b_evBoxOk 6 ⟨3679, 3711, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_227 :
    b5bl_05b_evBoxOk 6 ⟨3711, 3743, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_228 :
    b5bl_05b_evBoxOk 6 ⟨3743, 3775, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_229 :
    b5bl_05b_evBoxOk 6 ⟨3775, 3807, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_230 :
    b5bl_05b_evBoxOk 6 ⟨3807, 3839, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_231 :
    b5bl_05b_evBoxOk 6 ⟨3839, 3871, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_232 :
    b5bl_05b_evBoxOk 6 ⟨3871, 3903, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_233 :
    b5bl_05b_evBoxOk 6 ⟨3903, 3935, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_234 :
    b5bl_05b_evBoxOk 6 ⟨3935, 3967, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_235 :
    b5bl_05b_evBoxOk 6 ⟨3967, 3999, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_236 :
    b5bl_05b_evBoxOk 6 ⟨3999, 4031, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_237 :
    b5bl_05b_evBoxOk 6 ⟨4031, 4063, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_238 :
    b5bl_05b_evBoxOk 6 ⟨4063, 4095, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_239 :
    b5bl_05b_evBoxOk 6 ⟨4095, 4127, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_240 :
    b5bl_05b_evBoxOk 6 ⟨4127, 4159, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_241 :
    b5bl_05b_evBoxOk 6 ⟨4159, 4191, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_242 :
    b5bl_05b_evBoxOk 6 ⟨4191, 4223, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_243 :
    b5bl_05b_evBoxOk 6 ⟨4223, 4255, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_244 :
    b5bl_05b_evBoxOk 6 ⟨4255, 4287, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_245 :
    b5bl_05b_evBoxOk 6 ⟨4287, 4319, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_246 :
    b5bl_05b_evBoxOk 6 ⟨4319, 4351, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_247 :
    b5bl_05b_evBoxOk 6 ⟨4351, 4415, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_248 :
    b5bl_05b_evBoxOk 6 ⟨4415, 4479, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_249 :
    b5bl_05b_evBoxOk 6 ⟨4479, 4543, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_250 :
    b5bl_05b_evBoxOk 6 ⟨4543, 4607, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_251 :
    b5bl_05b_evBoxOk 6 ⟨4607, 4671, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_252 :
    b5bl_05b_evBoxOk 6 ⟨4671, 4735, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_253 :
    b5bl_05b_evBoxOk 6 ⟨4735, 4799, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_254 :
    b5bl_05b_evBoxOk 6 ⟨4799, 4863, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_255 :
    b5bl_05b_evBoxOk 6 ⟨4863, 4927, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_256 :
    b5bl_05b_evBoxOk 6 ⟨4927, 4991, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_257 :
    b5bl_05b_evBoxOk 6 ⟨4991, 5055, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_258 :
    b5bl_05b_evBoxOk 6 ⟨5055, 5119, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_259 :
    b5bl_05b_evBoxOk 6 ⟨5119, 5183, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_260 :
    b5bl_05b_evBoxOk 6 ⟨5183, 5247, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_261 :
    b5bl_05b_evBoxOk 6 ⟨5247, 5311, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_262 :
    b5bl_05b_evBoxOk 6 ⟨5311, 5375, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_263 :
    b5bl_05b_evBoxOk 6 ⟨5375, 5439, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_264 :
    b5bl_05b_evBoxOk 6 ⟨5439, 5503, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_265 :
    b5bl_05b_evBoxOk 6 ⟨5503, 5567, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_266 :
    b5bl_05b_evBoxOk 6 ⟨5567, 5631, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_267 :
    b5bl_05b_evBoxOk 6 ⟨5631, 5695, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_268 :
    b5bl_05b_evBoxOk 6 ⟨5695, 5759, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_269 :
    b5bl_05b_evBoxOk 6 ⟨5759, 5887, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_270 :
    b5bl_05b_evBoxOk 6 ⟨5887, 6015, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_271 :
    b5bl_05b_evBoxOk 6 ⟨6015, 6143, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_272 :
    b5bl_05b_evBoxOk 6 ⟨6143, 6271, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_273 :
    b5bl_05b_evBoxOk 6 ⟨6271, 6399, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_274 :
    b5bl_05b_evBoxOk 6 ⟨6399, 6527, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_275 :
    b5bl_05b_evBoxOk 6 ⟨6527, 6655, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_276 :
    b5bl_05b_evBoxOk 6 ⟨6655, 6783, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_277 :
    b5bl_05b_evBoxOk 6 ⟨6783, 6911, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_278 :
    b5bl_05b_evBoxOk 6 ⟨6911, 7039, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_279 :
    b5bl_05b_evBoxOk 6 ⟨7039, 7167, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_280 :
    b5bl_05b_evBoxOk 6 ⟨7167, 7295, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_281 :
    b5bl_05b_evBoxOk 6 ⟨7295, 7423, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_282 :
    b5bl_05b_evBoxOk 6 ⟨7423, 7551, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_283 :
    b5bl_05b_evBoxOk 6 ⟨7551, 7679, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_284 :
    b5bl_05b_evBoxOk 6 ⟨7679, 7807, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_285 :
    b5bl_05b_evBoxOk 6 ⟨7807, 7935, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_286 :
    b5bl_05b_evBoxOk 6 ⟨7935, 8063, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_287 :
    b5bl_05b_evBoxOk 6 ⟨8063, 8191, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_288 :
    b5bl_05b_evBoxOk 6 ⟨8191, 8319, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_289 :
    b5bl_05b_evBoxOk 6 ⟨8319, 8447, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_290 :
    b5bl_05b_evBoxOk 6 ⟨8447, 8575, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_291 :
    b5bl_05b_evBoxOk 6 ⟨8575, 8831, 256, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_292 :
    b5bl_05b_evBoxOk 6 ⟨8831, 9087, 256, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_293 :
    b5bl_05b_evBoxOk 6 ⟨9087, 9343, 256, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_294 :
    b5bl_05b_evBoxOk 6 ⟨9343, 9599, 256, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_295 :
    b5bl_05b_evBoxOk 6 ⟨9599, 9855, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_296 :
    b5bl_05b_evBoxOk 6 ⟨9855, 10111, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_297 :
    b5bl_05b_evBoxOk 6 ⟨10111, 10367, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_298 :
    b5bl_05b_evBoxOk 6 ⟨10367, 10623, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_299 :
    b5bl_05b_evBoxOk 6 ⟨10623, 10879, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_300 :
    b5bl_05b_evBoxOk 6 ⟨10879, 11135, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_301 :
    b5bl_05b_evBoxOk 6 ⟨11135, 11391, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_302 :
    b5bl_05b_evBoxOk 6 ⟨11391, 11647, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_303 :
    b5bl_05b_evBoxOk 6 ⟨11647, 11903, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_304 :
    b5bl_05b_evBoxOk 6 ⟨11903, 12288, 256, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5bl_05b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      2177 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      7 1 (b5bl_05b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_59 <|
  hr
private theorem b5bl_05b_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      2511 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      2177 256 (b5bl_05b_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_119 <|
  hr
private theorem b5bl_05b_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      2847 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      2511 256 (b5bl_05b_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_179 <|
  hr
private theorem b5bl_05b_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      4127 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      2847 256 (b5bl_05b_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_239 <|
  hr
private theorem b5bl_05b_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      10879 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      4127 256 (b5bl_05b_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_299 <|
  hr
private theorem b5bl_05b_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      10879 256 b5bl_05b_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_ev6_304 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5bl_05b_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_m11 b5bl_05b_m12 b5bl_05b_m22
      b5bl_05b_m11Col b5bl_05b_m12Col b5bl_05b_m22Col
      b5bl_05b_hsI b5bl_05b_hσI b5bl_05b_heI
      6 48 1
      7 1 b5bl_05b_ev6_boxes = true :=
  b5bl_05b_ev6_ok_s0 <|
  b5bl_05b_ev6_ok_s1 <|
  b5bl_05b_ev6_ok_s2 <|
  b5bl_05b_ev6_ok_s3 <|
  b5bl_05b_ev6_ok_s4 <|
  b5bl_05b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
