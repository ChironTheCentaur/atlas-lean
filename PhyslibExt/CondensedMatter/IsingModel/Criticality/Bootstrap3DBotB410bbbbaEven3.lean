/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbaCore

/-!
# Mixed Even Chunk 3 for `[0.51805,0.5184]x[1.37375,1.374375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b4_10bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbba_ev6_0 :
    b4_10bbbba_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_1 :
    b4_10bbbba_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_2 :
    b4_10bbbba_evBoxOk 6 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_3 :
    b4_10bbbba_evBoxOk 6 ⟨1797, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_4 :
    b4_10bbbba_evBoxOk 6 ⟨1801, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_5 :
    b4_10bbbba_evBoxOk 6 ⟨1805, 1809, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_6 :
    b4_10bbbba_evBoxOk 6 ⟨1809, 1813, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_7 :
    b4_10bbbba_evBoxOk 6 ⟨1813, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_8 :
    b4_10bbbba_evBoxOk 6 ⟨1817, 1821, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_9 :
    b4_10bbbba_evBoxOk 6 ⟨1821, 1825, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_10 :
    b4_10bbbba_evBoxOk 6 ⟨1825, 1833, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_11 :
    b4_10bbbba_evBoxOk 6 ⟨1833, 1841, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_12 :
    b4_10bbbba_evBoxOk 6 ⟨1841, 1849, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_13 :
    b4_10bbbba_evBoxOk 6 ⟨1849, 1857, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_14 :
    b4_10bbbba_evBoxOk 6 ⟨1857, 1865, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_15 :
    b4_10bbbba_evBoxOk 6 ⟨1865, 1873, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_16 :
    b4_10bbbba_evBoxOk 6 ⟨1873, 1881, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_17 :
    b4_10bbbba_evBoxOk 6 ⟨1881, 1889, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_18 :
    b4_10bbbba_evBoxOk 6 ⟨1889, 1897, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_19 :
    b4_10bbbba_evBoxOk 6 ⟨1897, 1905, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_20 :
    b4_10bbbba_evBoxOk 6 ⟨1905, 1913, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_21 :
    b4_10bbbba_evBoxOk 6 ⟨1913, 1921, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_22 :
    b4_10bbbba_evBoxOk 6 ⟨1921, 1929, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_23 :
    b4_10bbbba_evBoxOk 6 ⟨1929, 1937, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_24 :
    b4_10bbbba_evBoxOk 6 ⟨1937, 1945, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_25 :
    b4_10bbbba_evBoxOk 6 ⟨1945, 1953, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_26 :
    b4_10bbbba_evBoxOk 6 ⟨1953, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_27 :
    b4_10bbbba_evBoxOk 6 ⟨1969, 1985, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_28 :
    b4_10bbbba_evBoxOk 6 ⟨1985, 2001, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_29 :
    b4_10bbbba_evBoxOk 6 ⟨2001, 2017, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_30 :
    b4_10bbbba_evBoxOk 6 ⟨2017, 2033, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_31 :
    b4_10bbbba_evBoxOk 6 ⟨2033, 2049, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_32 :
    b4_10bbbba_evBoxOk 6 ⟨2049, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_33 :
    b4_10bbbba_evBoxOk 6 ⟨2065, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_34 :
    b4_10bbbba_evBoxOk 6 ⟨2081, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_35 :
    b4_10bbbba_evBoxOk 6 ⟨2097, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_36 :
    b4_10bbbba_evBoxOk 6 ⟨2113, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_37 :
    b4_10bbbba_evBoxOk 6 ⟨2129, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_38 :
    b4_10bbbba_evBoxOk 6 ⟨2145, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_39 :
    b4_10bbbba_evBoxOk 6 ⟨2161, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_40 :
    b4_10bbbba_evBoxOk 6 ⟨2177, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_41 :
    b4_10bbbba_evBoxOk 6 ⟨2193, 2209, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_42 :
    b4_10bbbba_evBoxOk 6 ⟨2209, 2225, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_43 :
    b4_10bbbba_evBoxOk 6 ⟨2225, 2233, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_44 :
    b4_10bbbba_evBoxOk 6 ⟨2233, 2241, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_45 :
    b4_10bbbba_evBoxOk 6 ⟨2241, 2249, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_46 :
    b4_10bbbba_evBoxOk 6 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_47 :
    b4_10bbbba_evBoxOk 6 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_48 :
    b4_10bbbba_evBoxOk 6 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_49 :
    b4_10bbbba_evBoxOk 6 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_50 :
    b4_10bbbba_evBoxOk 6 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_51 :
    b4_10bbbba_evBoxOk 6 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_52 :
    b4_10bbbba_evBoxOk 6 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_53 :
    b4_10bbbba_evBoxOk 6 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_54 :
    b4_10bbbba_evBoxOk 6 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_55 :
    b4_10bbbba_evBoxOk 6 ⟨2321, 2329, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_56 :
    b4_10bbbba_evBoxOk 6 ⟨2329, 2337, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_57 :
    b4_10bbbba_evBoxOk 6 ⟨2337, 2345, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_58 :
    b4_10bbbba_evBoxOk 6 ⟨2345, 2353, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_59 :
    b4_10bbbba_evBoxOk 6 ⟨2353, 2361, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_60 :
    b4_10bbbba_evBoxOk 6 ⟨2361, 2369, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_61 :
    b4_10bbbba_evBoxOk 6 ⟨2369, 2377, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_62 :
    b4_10bbbba_evBoxOk 6 ⟨2377, 2385, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_63 :
    b4_10bbbba_evBoxOk 6 ⟨2385, 2393, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_64 :
    b4_10bbbba_evBoxOk 6 ⟨2393, 2401, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_65 :
    b4_10bbbba_evBoxOk 6 ⟨2401, 2409, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_66 :
    b4_10bbbba_evBoxOk 6 ⟨2409, 2413, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_67 :
    b4_10bbbba_evBoxOk 6 ⟨2413, 2417, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_68 :
    b4_10bbbba_evBoxOk 6 ⟨2417, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_69 :
    b4_10bbbba_evBoxOk 6 ⟨2421, 2425, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_70 :
    b4_10bbbba_evBoxOk 6 ⟨2425, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_71 :
    b4_10bbbba_evBoxOk 6 ⟨2429, 2433, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_72 :
    b4_10bbbba_evBoxOk 6 ⟨2433, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_73 :
    b4_10bbbba_evBoxOk 6 ⟨2437, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_74 :
    b4_10bbbba_evBoxOk 6 ⟨2441, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_75 :
    b4_10bbbba_evBoxOk 6 ⟨2445, 2449, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_76 :
    b4_10bbbba_evBoxOk 6 ⟨2449, 2453, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_77 :
    b4_10bbbba_evBoxOk 6 ⟨2453, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_78 :
    b4_10bbbba_evBoxOk 6 ⟨2457, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_79 :
    b4_10bbbba_evBoxOk 6 ⟨2461, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_80 :
    b4_10bbbba_evBoxOk 6 ⟨2465, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_81 :
    b4_10bbbba_evBoxOk 6 ⟨2469, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_82 :
    b4_10bbbba_evBoxOk 6 ⟨2473, 2477, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_83 :
    b4_10bbbba_evBoxOk 6 ⟨2477, 2479, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_84 :
    b4_10bbbba_evBoxOk 6 ⟨2479, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_85 :
    b4_10bbbba_evBoxOk 6 ⟨2481, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_86 :
    b4_10bbbba_evBoxOk 6 ⟨2483, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_87 :
    b4_10bbbba_evBoxOk 6 ⟨2485, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_88 :
    b4_10bbbba_evBoxOk 6 ⟨2487, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_89 :
    b4_10bbbba_evBoxOk 6 ⟨2489, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_90 :
    b4_10bbbba_evBoxOk 6 ⟨2491, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_91 :
    b4_10bbbba_evBoxOk 6 ⟨2493, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_92 :
    b4_10bbbba_evBoxOk 6 ⟨2495, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_93 :
    b4_10bbbba_evBoxOk 6 ⟨2497, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_94 :
    b4_10bbbba_evBoxOk 6 ⟨2499, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_95 :
    b4_10bbbba_evBoxOk 6 ⟨2501, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_96 :
    b4_10bbbba_evBoxOk 6 ⟨2503, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_97 :
    b4_10bbbba_evBoxOk 6 ⟨2505, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_98 :
    b4_10bbbba_evBoxOk 6 ⟨2507, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_99 :
    b4_10bbbba_evBoxOk 6 ⟨2509, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_100 :
    b4_10bbbba_evBoxOk 6 ⟨2511, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_101 :
    b4_10bbbba_evBoxOk 6 ⟨2513, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_102 :
    b4_10bbbba_evBoxOk 6 ⟨2515, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_103 :
    b4_10bbbba_evBoxOk 6 ⟨2517, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_104 :
    b4_10bbbba_evBoxOk 6 ⟨2519, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_105 :
    b4_10bbbba_evBoxOk 6 ⟨2521, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_106 :
    b4_10bbbba_evBoxOk 6 ⟨2523, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_107 :
    b4_10bbbba_evBoxOk 6 ⟨2525, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_108 :
    b4_10bbbba_evBoxOk 6 ⟨2527, 2529, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_109 :
    b4_10bbbba_evBoxOk 6 ⟨2529, 2533, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_110 :
    b4_10bbbba_evBoxOk 6 ⟨2533, 2537, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_111 :
    b4_10bbbba_evBoxOk 6 ⟨2537, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_112 :
    b4_10bbbba_evBoxOk 6 ⟨2541, 2545, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_113 :
    b4_10bbbba_evBoxOk 6 ⟨2545, 2549, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_114 :
    b4_10bbbba_evBoxOk 6 ⟨2549, 2553, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_115 :
    b4_10bbbba_evBoxOk 6 ⟨2553, 2557, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_116 :
    b4_10bbbba_evBoxOk 6 ⟨2557, 2561, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_117 :
    b4_10bbbba_evBoxOk 6 ⟨2561, 2565, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_118 :
    b4_10bbbba_evBoxOk 6 ⟨2565, 2569, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_119 :
    b4_10bbbba_evBoxOk 6 ⟨2569, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_120 :
    b4_10bbbba_evBoxOk 6 ⟨2573, 2577, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_121 :
    b4_10bbbba_evBoxOk 6 ⟨2577, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_122 :
    b4_10bbbba_evBoxOk 6 ⟨2581, 2585, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_123 :
    b4_10bbbba_evBoxOk 6 ⟨2585, 2589, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_124 :
    b4_10bbbba_evBoxOk 6 ⟨2589, 2593, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_125 :
    b4_10bbbba_evBoxOk 6 ⟨2593, 2597, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_126 :
    b4_10bbbba_evBoxOk 6 ⟨2597, 2601, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_127 :
    b4_10bbbba_evBoxOk 6 ⟨2601, 2605, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_128 :
    b4_10bbbba_evBoxOk 6 ⟨2605, 2613, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_129 :
    b4_10bbbba_evBoxOk 6 ⟨2613, 2621, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_130 :
    b4_10bbbba_evBoxOk 6 ⟨2621, 2629, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_131 :
    b4_10bbbba_evBoxOk 6 ⟨2629, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_132 :
    b4_10bbbba_evBoxOk 6 ⟨2637, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_133 :
    b4_10bbbba_evBoxOk 6 ⟨2645, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_134 :
    b4_10bbbba_evBoxOk 6 ⟨2653, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_135 :
    b4_10bbbba_evBoxOk 6 ⟨2661, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_136 :
    b4_10bbbba_evBoxOk 6 ⟨2669, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_137 :
    b4_10bbbba_evBoxOk 6 ⟨2677, 2685, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_138 :
    b4_10bbbba_evBoxOk 6 ⟨2685, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_139 :
    b4_10bbbba_evBoxOk 6 ⟨2693, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_140 :
    b4_10bbbba_evBoxOk 6 ⟨2701, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_141 :
    b4_10bbbba_evBoxOk 6 ⟨2709, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_142 :
    b4_10bbbba_evBoxOk 6 ⟨2717, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_143 :
    b4_10bbbba_evBoxOk 6 ⟨2725, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_144 :
    b4_10bbbba_evBoxOk 6 ⟨2733, 2741, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_145 :
    b4_10bbbba_evBoxOk 6 ⟨2741, 2749, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_146 :
    b4_10bbbba_evBoxOk 6 ⟨2749, 2757, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_147 :
    b4_10bbbba_evBoxOk 6 ⟨2757, 2765, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_148 :
    b4_10bbbba_evBoxOk 6 ⟨2765, 2773, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_149 :
    b4_10bbbba_evBoxOk 6 ⟨2773, 2781, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_150 :
    b4_10bbbba_evBoxOk 6 ⟨2781, 2789, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_151 :
    b4_10bbbba_evBoxOk 6 ⟨2789, 2797, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_152 :
    b4_10bbbba_evBoxOk 6 ⟨2797, 2805, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_153 :
    b4_10bbbba_evBoxOk 6 ⟨2805, 2813, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_154 :
    b4_10bbbba_evBoxOk 6 ⟨2813, 2821, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_155 :
    b4_10bbbba_evBoxOk 6 ⟨2821, 2829, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_156 :
    b4_10bbbba_evBoxOk 6 ⟨2829, 2837, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_157 :
    b4_10bbbba_evBoxOk 6 ⟨2837, 2845, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_158 :
    b4_10bbbba_evBoxOk 6 ⟨2845, 2861, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_159 :
    b4_10bbbba_evBoxOk 6 ⟨2861, 2877, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_160 :
    b4_10bbbba_evBoxOk 6 ⟨2877, 2893, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_161 :
    b4_10bbbba_evBoxOk 6 ⟨2893, 2909, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_162 :
    b4_10bbbba_evBoxOk 6 ⟨2909, 2925, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_163 :
    b4_10bbbba_evBoxOk 6 ⟨2925, 2941, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_164 :
    b4_10bbbba_evBoxOk 6 ⟨2941, 2957, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_165 :
    b4_10bbbba_evBoxOk 6 ⟨2957, 2973, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_166 :
    b4_10bbbba_evBoxOk 6 ⟨2973, 2989, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_167 :
    b4_10bbbba_evBoxOk 6 ⟨2989, 3005, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_168 :
    b4_10bbbba_evBoxOk 6 ⟨3005, 3021, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_169 :
    b4_10bbbba_evBoxOk 6 ⟨3021, 3037, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_170 :
    b4_10bbbba_evBoxOk 6 ⟨3037, 3053, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_171 :
    b4_10bbbba_evBoxOk 6 ⟨3053, 3069, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_172 :
    b4_10bbbba_evBoxOk 6 ⟨3069, 3085, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_173 :
    b4_10bbbba_evBoxOk 6 ⟨3085, 3101, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_174 :
    b4_10bbbba_evBoxOk 6 ⟨3101, 3117, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_175 :
    b4_10bbbba_evBoxOk 6 ⟨3117, 3133, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_176 :
    b4_10bbbba_evBoxOk 6 ⟨3133, 3149, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_177 :
    b4_10bbbba_evBoxOk 6 ⟨3149, 3165, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_178 :
    b4_10bbbba_evBoxOk 6 ⟨3165, 3181, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_179 :
    b4_10bbbba_evBoxOk 6 ⟨3181, 3197, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_180 :
    b4_10bbbba_evBoxOk 6 ⟨3197, 3213, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_181 :
    b4_10bbbba_evBoxOk 6 ⟨3213, 3229, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_182 :
    b4_10bbbba_evBoxOk 6 ⟨3229, 3245, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_183 :
    b4_10bbbba_evBoxOk 6 ⟨3245, 3261, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_184 :
    b4_10bbbba_evBoxOk 6 ⟨3261, 3277, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_185 :
    b4_10bbbba_evBoxOk 6 ⟨3277, 3293, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_186 :
    b4_10bbbba_evBoxOk 6 ⟨3293, 3309, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_187 :
    b4_10bbbba_evBoxOk 6 ⟨3309, 3325, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_188 :
    b4_10bbbba_evBoxOk 6 ⟨3325, 3341, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_189 :
    b4_10bbbba_evBoxOk 6 ⟨3341, 3357, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_190 :
    b4_10bbbba_evBoxOk 6 ⟨3357, 3373, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_191 :
    b4_10bbbba_evBoxOk 6 ⟨3373, 3389, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_192 :
    b4_10bbbba_evBoxOk 6 ⟨3389, 3405, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_193 :
    b4_10bbbba_evBoxOk 6 ⟨3405, 3421, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_194 :
    b4_10bbbba_evBoxOk 6 ⟨3421, 3437, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_195 :
    b4_10bbbba_evBoxOk 6 ⟨3437, 3453, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_196 :
    b4_10bbbba_evBoxOk 6 ⟨3453, 3469, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_197 :
    b4_10bbbba_evBoxOk 6 ⟨3469, 3485, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_198 :
    b4_10bbbba_evBoxOk 6 ⟨3485, 3501, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_199 :
    b4_10bbbba_evBoxOk 6 ⟨3501, 3517, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_200 :
    b4_10bbbba_evBoxOk 6 ⟨3517, 3533, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_201 :
    b4_10bbbba_evBoxOk 6 ⟨3533, 3565, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_202 :
    b4_10bbbba_evBoxOk 6 ⟨3565, 3597, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_203 :
    b4_10bbbba_evBoxOk 6 ⟨3597, 3629, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_204 :
    b4_10bbbba_evBoxOk 6 ⟨3629, 3661, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_205 :
    b4_10bbbba_evBoxOk 6 ⟨3661, 3693, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_206 :
    b4_10bbbba_evBoxOk 6 ⟨3693, 3725, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_207 :
    b4_10bbbba_evBoxOk 6 ⟨3725, 3757, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_208 :
    b4_10bbbba_evBoxOk 6 ⟨3757, 3789, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_209 :
    b4_10bbbba_evBoxOk 6 ⟨3789, 3821, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_210 :
    b4_10bbbba_evBoxOk 6 ⟨3821, 3853, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_211 :
    b4_10bbbba_evBoxOk 6 ⟨3853, 3885, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_212 :
    b4_10bbbba_evBoxOk 6 ⟨3885, 3917, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_213 :
    b4_10bbbba_evBoxOk 6 ⟨3917, 3949, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_214 :
    b4_10bbbba_evBoxOk 6 ⟨3949, 3981, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_215 :
    b4_10bbbba_evBoxOk 6 ⟨3981, 4013, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_216 :
    b4_10bbbba_evBoxOk 6 ⟨4013, 4045, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_217 :
    b4_10bbbba_evBoxOk 6 ⟨4045, 4077, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_218 :
    b4_10bbbba_evBoxOk 6 ⟨4077, 4109, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_219 :
    b4_10bbbba_evBoxOk 6 ⟨4109, 4141, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_220 :
    b4_10bbbba_evBoxOk 6 ⟨4141, 4173, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_221 :
    b4_10bbbba_evBoxOk 6 ⟨4173, 4205, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_222 :
    b4_10bbbba_evBoxOk 6 ⟨4205, 4237, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_223 :
    b4_10bbbba_evBoxOk 6 ⟨4237, 4301, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_224 :
    b4_10bbbba_evBoxOk 6 ⟨4301, 4365, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_225 :
    b4_10bbbba_evBoxOk 6 ⟨4365, 4429, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_226 :
    b4_10bbbba_evBoxOk 6 ⟨4429, 4493, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_227 :
    b4_10bbbba_evBoxOk 6 ⟨4493, 4557, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_228 :
    b4_10bbbba_evBoxOk 6 ⟨4557, 4621, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_229 :
    b4_10bbbba_evBoxOk 6 ⟨4621, 4685, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_230 :
    b4_10bbbba_evBoxOk 6 ⟨4685, 4749, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_231 :
    b4_10bbbba_evBoxOk 6 ⟨4749, 4813, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_232 :
    b4_10bbbba_evBoxOk 6 ⟨4813, 4877, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_233 :
    b4_10bbbba_evBoxOk 6 ⟨4877, 4941, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_234 :
    b4_10bbbba_evBoxOk 6 ⟨4941, 5005, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_235 :
    b4_10bbbba_evBoxOk 6 ⟨5005, 5069, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_236 :
    b4_10bbbba_evBoxOk 6 ⟨5069, 5133, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_237 :
    b4_10bbbba_evBoxOk 6 ⟨5133, 5197, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_238 :
    b4_10bbbba_evBoxOk 6 ⟨5197, 5261, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_239 :
    b4_10bbbba_evBoxOk 6 ⟨5261, 5325, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_240 :
    b4_10bbbba_evBoxOk 6 ⟨5325, 5389, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_241 :
    b4_10bbbba_evBoxOk 6 ⟨5389, 5453, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_242 :
    b4_10bbbba_evBoxOk 6 ⟨5453, 5517, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_243 :
    b4_10bbbba_evBoxOk 6 ⟨5517, 5645, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_244 :
    b4_10bbbba_evBoxOk 6 ⟨5645, 5773, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_245 :
    b4_10bbbba_evBoxOk 6 ⟨5773, 5901, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_246 :
    b4_10bbbba_evBoxOk 6 ⟨5901, 6029, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_247 :
    b4_10bbbba_evBoxOk 6 ⟨6029, 6157, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_248 :
    b4_10bbbba_evBoxOk 6 ⟨6157, 6285, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_249 :
    b4_10bbbba_evBoxOk 6 ⟨6285, 6413, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_250 :
    b4_10bbbba_evBoxOk 6 ⟨6413, 6541, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_251 :
    b4_10bbbba_evBoxOk 6 ⟨6541, 6669, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_252 :
    b4_10bbbba_evBoxOk 6 ⟨6669, 6797, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_253 :
    b4_10bbbba_evBoxOk 6 ⟨6797, 6925, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_254 :
    b4_10bbbba_evBoxOk 6 ⟨6925, 7053, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_255 :
    b4_10bbbba_evBoxOk 6 ⟨7053, 7181, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_256 :
    b4_10bbbba_evBoxOk 6 ⟨7181, 7309, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_257 :
    b4_10bbbba_evBoxOk 6 ⟨7309, 7437, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_258 :
    b4_10bbbba_evBoxOk 6 ⟨7437, 7565, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_259 :
    b4_10bbbba_evBoxOk 6 ⟨7565, 7693, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_260 :
    b4_10bbbba_evBoxOk 6 ⟨7693, 7821, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_261 :
    b4_10bbbba_evBoxOk 6 ⟨7821, 7949, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_262 :
    b4_10bbbba_evBoxOk 6 ⟨7949, 8077, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_263 :
    b4_10bbbba_evBoxOk 6 ⟨8077, 8333, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_264 :
    b4_10bbbba_evBoxOk 6 ⟨8333, 8589, 256, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_265 :
    b4_10bbbba_evBoxOk 6 ⟨8589, 8845, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_266 :
    b4_10bbbba_evBoxOk 6 ⟨8845, 9101, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_267 :
    b4_10bbbba_evBoxOk 6 ⟨9101, 9357, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_268 :
    b4_10bbbba_evBoxOk 6 ⟨9357, 9613, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_269 :
    b4_10bbbba_evBoxOk 6 ⟨9613, 9869, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_270 :
    b4_10bbbba_evBoxOk 6 ⟨9869, 10125, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_271 :
    b4_10bbbba_evBoxOk 6 ⟨10125, 10381, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_272 :
    b4_10bbbba_evBoxOk 6 ⟨10381, 10637, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_273 :
    b4_10bbbba_evBoxOk 6 ⟨10637, 10893, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_274 :
    b4_10bbbba_evBoxOk 6 ⟨10893, 11149, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_275 :
    b4_10bbbba_evBoxOk 6 ⟨11149, 11405, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_276 :
    b4_10bbbba_evBoxOk 6 ⟨11405, 11661, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_277 :
    b4_10bbbba_evBoxOk 6 ⟨11661, 11917, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_278 :
    b4_10bbbba_evBoxOk 6 ⟨11917, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10bbbba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      6 48 1
      2361 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      6 48 1
      7 1 (b4_10bbbba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_59 <|
  hr
private theorem b4_10bbbba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      6 48 1
      2573 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      6 48 1
      2361 256 (b4_10bbbba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_119 <|
  hr
private theorem b4_10bbbba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      6 48 1
      3197 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      6 48 1
      2573 256 (b4_10bbbba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_179 <|
  hr
private theorem b4_10bbbba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      6 48 1
      5325 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      6 48 1
      3197 256 (b4_10bbbba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_239 <|
  hr
private theorem b4_10bbbba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      6 48 1
      5325 256 b4_10bbbba_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10bbbba_ev6_278 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_10bbbba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbba_m11 b4_10bbbba_m12 b4_10bbbba_m22
      b4_10bbbba_m11Col b4_10bbbba_m12Col b4_10bbbba_m22Col
      b4_10bbbba_hsI b4_10bbbba_hσI b4_10bbbba_heI
      6 48 1
      7 1 b4_10bbbba_ev6_boxes = true :=
  b4_10bbbba_ev6_ok_s0 <|
  b4_10bbbba_ev6_ok_s1 <|
  b4_10bbbba_ev6_ok_s2 <|
  b4_10bbbba_ev6_ok_s3 <|
  b4_10bbbba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
