/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR04aCore

/-!
# Mixed Even Chunk 3 for `[0.5177,0.5184]x[1.380667,1.381375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b5ar_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_04a_ev6_0 :
    b5ar_04a_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_1 :
    b5ar_04a_evBoxOk 6 ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_2 :
    b5ar_04a_evBoxOk 6 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_3 :
    b5ar_04a_evBoxOk 6 ⟨1797, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_4 :
    b5ar_04a_evBoxOk 6 ⟨1801, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_5 :
    b5ar_04a_evBoxOk 6 ⟨1805, 1809, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_6 :
    b5ar_04a_evBoxOk 6 ⟨1809, 1813, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_7 :
    b5ar_04a_evBoxOk 6 ⟨1813, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_8 :
    b5ar_04a_evBoxOk 6 ⟨1817, 1821, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_9 :
    b5ar_04a_evBoxOk 6 ⟨1821, 1825, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_10 :
    b5ar_04a_evBoxOk 6 ⟨1825, 1829, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_11 :
    b5ar_04a_evBoxOk 6 ⟨1829, 1837, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_12 :
    b5ar_04a_evBoxOk 6 ⟨1837, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_13 :
    b5ar_04a_evBoxOk 6 ⟨1845, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_14 :
    b5ar_04a_evBoxOk 6 ⟨1853, 1861, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_15 :
    b5ar_04a_evBoxOk 6 ⟨1861, 1869, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_16 :
    b5ar_04a_evBoxOk 6 ⟨1869, 1877, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_17 :
    b5ar_04a_evBoxOk 6 ⟨1877, 1885, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_18 :
    b5ar_04a_evBoxOk 6 ⟨1885, 1893, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_19 :
    b5ar_04a_evBoxOk 6 ⟨1893, 1901, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_20 :
    b5ar_04a_evBoxOk 6 ⟨1901, 1909, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_21 :
    b5ar_04a_evBoxOk 6 ⟨1909, 1917, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_22 :
    b5ar_04a_evBoxOk 6 ⟨1917, 1925, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_23 :
    b5ar_04a_evBoxOk 6 ⟨1925, 1933, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_24 :
    b5ar_04a_evBoxOk 6 ⟨1933, 1941, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_25 :
    b5ar_04a_evBoxOk 6 ⟨1941, 1949, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_26 :
    b5ar_04a_evBoxOk 6 ⟨1949, 1957, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_27 :
    b5ar_04a_evBoxOk 6 ⟨1957, 1965, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_28 :
    b5ar_04a_evBoxOk 6 ⟨1965, 1973, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_29 :
    b5ar_04a_evBoxOk 6 ⟨1973, 1981, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_30 :
    b5ar_04a_evBoxOk 6 ⟨1981, 1989, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_31 :
    b5ar_04a_evBoxOk 6 ⟨1989, 1997, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_32 :
    b5ar_04a_evBoxOk 6 ⟨1997, 2005, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_33 :
    b5ar_04a_evBoxOk 6 ⟨2005, 2013, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_34 :
    b5ar_04a_evBoxOk 6 ⟨2013, 2021, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_35 :
    b5ar_04a_evBoxOk 6 ⟨2021, 2029, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_36 :
    b5ar_04a_evBoxOk 6 ⟨2029, 2037, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_37 :
    b5ar_04a_evBoxOk 6 ⟨2037, 2045, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_38 :
    b5ar_04a_evBoxOk 6 ⟨2045, 2053, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_39 :
    b5ar_04a_evBoxOk 6 ⟨2053, 2061, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_40 :
    b5ar_04a_evBoxOk 6 ⟨2061, 2069, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_41 :
    b5ar_04a_evBoxOk 6 ⟨2069, 2077, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_42 :
    b5ar_04a_evBoxOk 6 ⟨2077, 2085, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_43 :
    b5ar_04a_evBoxOk 6 ⟨2085, 2093, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_44 :
    b5ar_04a_evBoxOk 6 ⟨2093, 2101, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_45 :
    b5ar_04a_evBoxOk 6 ⟨2101, 2109, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_46 :
    b5ar_04a_evBoxOk 6 ⟨2109, 2117, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_47 :
    b5ar_04a_evBoxOk 6 ⟨2117, 2125, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_48 :
    b5ar_04a_evBoxOk 6 ⟨2125, 2133, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_49 :
    b5ar_04a_evBoxOk 6 ⟨2133, 2141, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_50 :
    b5ar_04a_evBoxOk 6 ⟨2141, 2149, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_51 :
    b5ar_04a_evBoxOk 6 ⟨2149, 2157, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_52 :
    b5ar_04a_evBoxOk 6 ⟨2157, 2165, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_53 :
    b5ar_04a_evBoxOk 6 ⟨2165, 2173, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_54 :
    b5ar_04a_evBoxOk 6 ⟨2173, 2181, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_55 :
    b5ar_04a_evBoxOk 6 ⟨2181, 2189, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_56 :
    b5ar_04a_evBoxOk 6 ⟨2189, 2197, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_57 :
    b5ar_04a_evBoxOk 6 ⟨2197, 2205, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_58 :
    b5ar_04a_evBoxOk 6 ⟨2205, 2213, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_59 :
    b5ar_04a_evBoxOk 6 ⟨2213, 2221, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_60 :
    b5ar_04a_evBoxOk 6 ⟨2221, 2229, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_61 :
    b5ar_04a_evBoxOk 6 ⟨2229, 2237, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_62 :
    b5ar_04a_evBoxOk 6 ⟨2237, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_63 :
    b5ar_04a_evBoxOk 6 ⟨2245, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_64 :
    b5ar_04a_evBoxOk 6 ⟨2253, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_65 :
    b5ar_04a_evBoxOk 6 ⟨2261, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_66 :
    b5ar_04a_evBoxOk 6 ⟨2269, 2277, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_67 :
    b5ar_04a_evBoxOk 6 ⟨2277, 2285, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_68 :
    b5ar_04a_evBoxOk 6 ⟨2285, 2293, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_69 :
    b5ar_04a_evBoxOk 6 ⟨2293, 2301, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_70 :
    b5ar_04a_evBoxOk 6 ⟨2301, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_71 :
    b5ar_04a_evBoxOk 6 ⟨2309, 2317, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_72 :
    b5ar_04a_evBoxOk 6 ⟨2317, 2325, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_73 :
    b5ar_04a_evBoxOk 6 ⟨2325, 2333, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_74 :
    b5ar_04a_evBoxOk 6 ⟨2333, 2341, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_75 :
    b5ar_04a_evBoxOk 6 ⟨2341, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_76 :
    b5ar_04a_evBoxOk 6 ⟨2349, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_77 :
    b5ar_04a_evBoxOk 6 ⟨2357, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_78 :
    b5ar_04a_evBoxOk 6 ⟨2365, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_79 :
    b5ar_04a_evBoxOk 6 ⟨2373, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_80 :
    b5ar_04a_evBoxOk 6 ⟨2381, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_81 :
    b5ar_04a_evBoxOk 6 ⟨2389, 2397, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_82 :
    b5ar_04a_evBoxOk 6 ⟨2397, 2405, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_83 :
    b5ar_04a_evBoxOk 6 ⟨2405, 2413, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_84 :
    b5ar_04a_evBoxOk 6 ⟨2413, 2417, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_85 :
    b5ar_04a_evBoxOk 6 ⟨2417, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_86 :
    b5ar_04a_evBoxOk 6 ⟨2421, 2425, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_87 :
    b5ar_04a_evBoxOk 6 ⟨2425, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_88 :
    b5ar_04a_evBoxOk 6 ⟨2429, 2433, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_89 :
    b5ar_04a_evBoxOk 6 ⟨2433, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_90 :
    b5ar_04a_evBoxOk 6 ⟨2437, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_91 :
    b5ar_04a_evBoxOk 6 ⟨2441, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_92 :
    b5ar_04a_evBoxOk 6 ⟨2445, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_93 :
    b5ar_04a_evBoxOk 6 ⟨2449, 2453, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_94 :
    b5ar_04a_evBoxOk 6 ⟨2453, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_95 :
    b5ar_04a_evBoxOk 6 ⟨2457, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_96 :
    b5ar_04a_evBoxOk 6 ⟨2461, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_97 :
    b5ar_04a_evBoxOk 6 ⟨2465, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_98 :
    b5ar_04a_evBoxOk 6 ⟨2469, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_99 :
    b5ar_04a_evBoxOk 6 ⟨2473, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_100 :
    b5ar_04a_evBoxOk 6 ⟨2477, 2481, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_101 :
    b5ar_04a_evBoxOk 6 ⟨2481, 2485, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_102 :
    b5ar_04a_evBoxOk 6 ⟨2485, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_103 :
    b5ar_04a_evBoxOk 6 ⟨2487, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_104 :
    b5ar_04a_evBoxOk 6 ⟨2489, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_105 :
    b5ar_04a_evBoxOk 6 ⟨2491, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_106 :
    b5ar_04a_evBoxOk 6 ⟨2493, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_107 :
    b5ar_04a_evBoxOk 6 ⟨2495, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_108 :
    b5ar_04a_evBoxOk 6 ⟨2497, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_109 :
    b5ar_04a_evBoxOk 6 ⟨2499, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_110 :
    b5ar_04a_evBoxOk 6 ⟨2501, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_111 :
    b5ar_04a_evBoxOk 6 ⟨2503, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_112 :
    b5ar_04a_evBoxOk 6 ⟨2505, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_113 :
    b5ar_04a_evBoxOk 6 ⟨2507, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_114 :
    b5ar_04a_evBoxOk 6 ⟨2509, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_115 :
    b5ar_04a_evBoxOk 6 ⟨2511, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_116 :
    b5ar_04a_evBoxOk 6 ⟨2513, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_117 :
    b5ar_04a_evBoxOk 6 ⟨2515, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_118 :
    b5ar_04a_evBoxOk 6 ⟨2517, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_119 :
    b5ar_04a_evBoxOk 6 ⟨2519, 2523, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_120 :
    b5ar_04a_evBoxOk 6 ⟨2523, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_121 :
    b5ar_04a_evBoxOk 6 ⟨2527, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_122 :
    b5ar_04a_evBoxOk 6 ⟨2531, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_123 :
    b5ar_04a_evBoxOk 6 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_124 :
    b5ar_04a_evBoxOk 6 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_125 :
    b5ar_04a_evBoxOk 6 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_126 :
    b5ar_04a_evBoxOk 6 ⟨2547, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_127 :
    b5ar_04a_evBoxOk 6 ⟨2551, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_128 :
    b5ar_04a_evBoxOk 6 ⟨2555, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_129 :
    b5ar_04a_evBoxOk 6 ⟨2559, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_130 :
    b5ar_04a_evBoxOk 6 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_131 :
    b5ar_04a_evBoxOk 6 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_132 :
    b5ar_04a_evBoxOk 6 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_133 :
    b5ar_04a_evBoxOk 6 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_134 :
    b5ar_04a_evBoxOk 6 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_135 :
    b5ar_04a_evBoxOk 6 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_136 :
    b5ar_04a_evBoxOk 6 ⟨2587, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_137 :
    b5ar_04a_evBoxOk 6 ⟨2591, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_138 :
    b5ar_04a_evBoxOk 6 ⟨2595, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_139 :
    b5ar_04a_evBoxOk 6 ⟨2603, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_140 :
    b5ar_04a_evBoxOk 6 ⟨2611, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_141 :
    b5ar_04a_evBoxOk 6 ⟨2619, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_142 :
    b5ar_04a_evBoxOk 6 ⟨2627, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_143 :
    b5ar_04a_evBoxOk 6 ⟨2635, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_144 :
    b5ar_04a_evBoxOk 6 ⟨2643, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_145 :
    b5ar_04a_evBoxOk 6 ⟨2651, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_146 :
    b5ar_04a_evBoxOk 6 ⟨2659, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_147 :
    b5ar_04a_evBoxOk 6 ⟨2667, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_148 :
    b5ar_04a_evBoxOk 6 ⟨2675, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_149 :
    b5ar_04a_evBoxOk 6 ⟨2683, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_150 :
    b5ar_04a_evBoxOk 6 ⟨2691, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_151 :
    b5ar_04a_evBoxOk 6 ⟨2699, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_152 :
    b5ar_04a_evBoxOk 6 ⟨2707, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_153 :
    b5ar_04a_evBoxOk 6 ⟨2715, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_154 :
    b5ar_04a_evBoxOk 6 ⟨2723, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_155 :
    b5ar_04a_evBoxOk 6 ⟨2731, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_156 :
    b5ar_04a_evBoxOk 6 ⟨2739, 2747, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_157 :
    b5ar_04a_evBoxOk 6 ⟨2747, 2755, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_158 :
    b5ar_04a_evBoxOk 6 ⟨2755, 2763, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_159 :
    b5ar_04a_evBoxOk 6 ⟨2763, 2771, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_160 :
    b5ar_04a_evBoxOk 6 ⟨2771, 2779, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_161 :
    b5ar_04a_evBoxOk 6 ⟨2779, 2787, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_162 :
    b5ar_04a_evBoxOk 6 ⟨2787, 2795, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_163 :
    b5ar_04a_evBoxOk 6 ⟨2795, 2811, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_164 :
    b5ar_04a_evBoxOk 6 ⟨2811, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_165 :
    b5ar_04a_evBoxOk 6 ⟨2827, 2843, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_166 :
    b5ar_04a_evBoxOk 6 ⟨2843, 2859, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_167 :
    b5ar_04a_evBoxOk 6 ⟨2859, 2875, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_168 :
    b5ar_04a_evBoxOk 6 ⟨2875, 2891, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_169 :
    b5ar_04a_evBoxOk 6 ⟨2891, 2907, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_170 :
    b5ar_04a_evBoxOk 6 ⟨2907, 2923, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_171 :
    b5ar_04a_evBoxOk 6 ⟨2923, 2939, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_172 :
    b5ar_04a_evBoxOk 6 ⟨2939, 2955, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_173 :
    b5ar_04a_evBoxOk 6 ⟨2955, 2971, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_174 :
    b5ar_04a_evBoxOk 6 ⟨2971, 2987, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_175 :
    b5ar_04a_evBoxOk 6 ⟨2987, 3003, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_176 :
    b5ar_04a_evBoxOk 6 ⟨3003, 3019, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_177 :
    b5ar_04a_evBoxOk 6 ⟨3019, 3035, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_178 :
    b5ar_04a_evBoxOk 6 ⟨3035, 3051, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_179 :
    b5ar_04a_evBoxOk 6 ⟨3051, 3067, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_180 :
    b5ar_04a_evBoxOk 6 ⟨3067, 3083, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_181 :
    b5ar_04a_evBoxOk 6 ⟨3083, 3099, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_182 :
    b5ar_04a_evBoxOk 6 ⟨3099, 3115, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_183 :
    b5ar_04a_evBoxOk 6 ⟨3115, 3131, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_184 :
    b5ar_04a_evBoxOk 6 ⟨3131, 3147, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_185 :
    b5ar_04a_evBoxOk 6 ⟨3147, 3163, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_186 :
    b5ar_04a_evBoxOk 6 ⟨3163, 3179, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_187 :
    b5ar_04a_evBoxOk 6 ⟨3179, 3195, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_188 :
    b5ar_04a_evBoxOk 6 ⟨3195, 3211, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_189 :
    b5ar_04a_evBoxOk 6 ⟨3211, 3227, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_190 :
    b5ar_04a_evBoxOk 6 ⟨3227, 3243, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_191 :
    b5ar_04a_evBoxOk 6 ⟨3243, 3259, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_192 :
    b5ar_04a_evBoxOk 6 ⟨3259, 3275, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_193 :
    b5ar_04a_evBoxOk 6 ⟨3275, 3291, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_194 :
    b5ar_04a_evBoxOk 6 ⟨3291, 3307, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_195 :
    b5ar_04a_evBoxOk 6 ⟨3307, 3323, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_196 :
    b5ar_04a_evBoxOk 6 ⟨3323, 3339, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_197 :
    b5ar_04a_evBoxOk 6 ⟨3339, 3355, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_198 :
    b5ar_04a_evBoxOk 6 ⟨3355, 3371, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_199 :
    b5ar_04a_evBoxOk 6 ⟨3371, 3387, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_200 :
    b5ar_04a_evBoxOk 6 ⟨3387, 3403, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_201 :
    b5ar_04a_evBoxOk 6 ⟨3403, 3419, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_202 :
    b5ar_04a_evBoxOk 6 ⟨3419, 3435, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_203 :
    b5ar_04a_evBoxOk 6 ⟨3435, 3451, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_204 :
    b5ar_04a_evBoxOk 6 ⟨3451, 3467, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_205 :
    b5ar_04a_evBoxOk 6 ⟨3467, 3499, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_206 :
    b5ar_04a_evBoxOk 6 ⟨3499, 3531, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_207 :
    b5ar_04a_evBoxOk 6 ⟨3531, 3563, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_208 :
    b5ar_04a_evBoxOk 6 ⟨3563, 3595, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_209 :
    b5ar_04a_evBoxOk 6 ⟨3595, 3627, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_210 :
    b5ar_04a_evBoxOk 6 ⟨3627, 3659, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_211 :
    b5ar_04a_evBoxOk 6 ⟨3659, 3691, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_212 :
    b5ar_04a_evBoxOk 6 ⟨3691, 3723, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_213 :
    b5ar_04a_evBoxOk 6 ⟨3723, 3755, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_214 :
    b5ar_04a_evBoxOk 6 ⟨3755, 3787, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_215 :
    b5ar_04a_evBoxOk 6 ⟨3787, 3819, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_216 :
    b5ar_04a_evBoxOk 6 ⟨3819, 3851, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_217 :
    b5ar_04a_evBoxOk 6 ⟨3851, 3883, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_218 :
    b5ar_04a_evBoxOk 6 ⟨3883, 3915, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_219 :
    b5ar_04a_evBoxOk 6 ⟨3915, 3947, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_220 :
    b5ar_04a_evBoxOk 6 ⟨3947, 3979, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_221 :
    b5ar_04a_evBoxOk 6 ⟨3979, 4011, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_222 :
    b5ar_04a_evBoxOk 6 ⟨4011, 4043, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_223 :
    b5ar_04a_evBoxOk 6 ⟨4043, 4075, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_224 :
    b5ar_04a_evBoxOk 6 ⟨4075, 4107, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_225 :
    b5ar_04a_evBoxOk 6 ⟨4107, 4139, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_226 :
    b5ar_04a_evBoxOk 6 ⟨4139, 4171, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_227 :
    b5ar_04a_evBoxOk 6 ⟨4171, 4203, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_228 :
    b5ar_04a_evBoxOk 6 ⟨4203, 4235, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_229 :
    b5ar_04a_evBoxOk 6 ⟨4235, 4267, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_230 :
    b5ar_04a_evBoxOk 6 ⟨4267, 4299, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_231 :
    b5ar_04a_evBoxOk 6 ⟨4299, 4331, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_232 :
    b5ar_04a_evBoxOk 6 ⟨4331, 4395, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_233 :
    b5ar_04a_evBoxOk 6 ⟨4395, 4459, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_234 :
    b5ar_04a_evBoxOk 6 ⟨4459, 4523, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_235 :
    b5ar_04a_evBoxOk 6 ⟨4523, 4587, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_236 :
    b5ar_04a_evBoxOk 6 ⟨4587, 4651, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_237 :
    b5ar_04a_evBoxOk 6 ⟨4651, 4715, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_238 :
    b5ar_04a_evBoxOk 6 ⟨4715, 4779, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_239 :
    b5ar_04a_evBoxOk 6 ⟨4779, 4843, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_240 :
    b5ar_04a_evBoxOk 6 ⟨4843, 4907, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_241 :
    b5ar_04a_evBoxOk 6 ⟨4907, 4971, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_242 :
    b5ar_04a_evBoxOk 6 ⟨4971, 5035, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_243 :
    b5ar_04a_evBoxOk 6 ⟨5035, 5099, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_244 :
    b5ar_04a_evBoxOk 6 ⟨5099, 5163, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_245 :
    b5ar_04a_evBoxOk 6 ⟨5163, 5227, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_246 :
    b5ar_04a_evBoxOk 6 ⟨5227, 5291, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_247 :
    b5ar_04a_evBoxOk 6 ⟨5291, 5355, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_248 :
    b5ar_04a_evBoxOk 6 ⟨5355, 5419, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_249 :
    b5ar_04a_evBoxOk 6 ⟨5419, 5483, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_250 :
    b5ar_04a_evBoxOk 6 ⟨5483, 5547, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_251 :
    b5ar_04a_evBoxOk 6 ⟨5547, 5611, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_252 :
    b5ar_04a_evBoxOk 6 ⟨5611, 5675, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_253 :
    b5ar_04a_evBoxOk 6 ⟨5675, 5803, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_254 :
    b5ar_04a_evBoxOk 6 ⟨5803, 5931, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_255 :
    b5ar_04a_evBoxOk 6 ⟨5931, 6059, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_256 :
    b5ar_04a_evBoxOk 6 ⟨6059, 6187, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_257 :
    b5ar_04a_evBoxOk 6 ⟨6187, 6315, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_258 :
    b5ar_04a_evBoxOk 6 ⟨6315, 6443, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_259 :
    b5ar_04a_evBoxOk 6 ⟨6443, 6571, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_260 :
    b5ar_04a_evBoxOk 6 ⟨6571, 6699, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_261 :
    b5ar_04a_evBoxOk 6 ⟨6699, 6827, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_262 :
    b5ar_04a_evBoxOk 6 ⟨6827, 6955, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_263 :
    b5ar_04a_evBoxOk 6 ⟨6955, 7083, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_264 :
    b5ar_04a_evBoxOk 6 ⟨7083, 7211, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_265 :
    b5ar_04a_evBoxOk 6 ⟨7211, 7339, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_266 :
    b5ar_04a_evBoxOk 6 ⟨7339, 7467, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_267 :
    b5ar_04a_evBoxOk 6 ⟨7467, 7595, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_268 :
    b5ar_04a_evBoxOk 6 ⟨7595, 7723, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_269 :
    b5ar_04a_evBoxOk 6 ⟨7723, 7851, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_270 :
    b5ar_04a_evBoxOk 6 ⟨7851, 7979, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_271 :
    b5ar_04a_evBoxOk 6 ⟨7979, 8107, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_272 :
    b5ar_04a_evBoxOk 6 ⟨8107, 8235, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_273 :
    b5ar_04a_evBoxOk 6 ⟨8235, 8363, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_274 :
    b5ar_04a_evBoxOk 6 ⟨8363, 8619, 256, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_275 :
    b5ar_04a_evBoxOk 6 ⟨8619, 8875, 256, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_276 :
    b5ar_04a_evBoxOk 6 ⟨8875, 9131, 256, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_277 :
    b5ar_04a_evBoxOk 6 ⟨9131, 9387, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_278 :
    b5ar_04a_evBoxOk 6 ⟨9387, 9643, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_279 :
    b5ar_04a_evBoxOk 6 ⟨9643, 9899, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_280 :
    b5ar_04a_evBoxOk 6 ⟨9899, 10155, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_281 :
    b5ar_04a_evBoxOk 6 ⟨10155, 10411, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_282 :
    b5ar_04a_evBoxOk 6 ⟨10411, 10667, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_283 :
    b5ar_04a_evBoxOk 6 ⟨10667, 10923, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_284 :
    b5ar_04a_evBoxOk 6 ⟨10923, 11179, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_285 :
    b5ar_04a_evBoxOk 6 ⟨11179, 11435, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_286 :
    b5ar_04a_evBoxOk 6 ⟨11435, 11691, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_287 :
    b5ar_04a_evBoxOk 6 ⟨11691, 11947, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_288 :
    b5ar_04a_evBoxOk 6 ⟨11947, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1
      2221 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1
      7 1 (b5ar_04a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_59 <|
  hr
private theorem b5ar_04a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1
      2523 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1
      2221 256 (b5ar_04a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_119 <|
  hr
private theorem b5ar_04a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1
      3067 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1
      2523 256 (b5ar_04a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_179 <|
  hr
private theorem b5ar_04a_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1
      4843 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1
      3067 256 (b5ar_04a_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_239 <|
  hr
private theorem b5ar_04a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1
      4843 256 b5ar_04a_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_ev6_288 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5ar_04a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1
      7 1 b5ar_04a_ev6_boxes = true :=
  b5ar_04a_ev6_ok_s0 <|
  b5ar_04a_ev6_ok_s1 <|
  b5ar_04a_ev6_ok_s2 <|
  b5ar_04a_ev6_ok_s3 <|
  b5ar_04a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
