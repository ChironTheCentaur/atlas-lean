/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL07bCore

/-!
# Mixed Even Chunk 3 for `[0.51805,0.5184]x[1.386313,1.38725]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b5bl_07b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_07b_ev6_0 :
    b5bl_07b_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_1 :
    b5bl_07b_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_2 :
    b5bl_07b_evBoxOk 6 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_3 :
    b5bl_07b_evBoxOk 6 ⟨1797, 1801, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_4 :
    b5bl_07b_evBoxOk 6 ⟨1801, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_5 :
    b5bl_07b_evBoxOk 6 ⟨1805, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_6 :
    b5bl_07b_evBoxOk 6 ⟨1809, 1813, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_7 :
    b5bl_07b_evBoxOk 6 ⟨1813, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_8 :
    b5bl_07b_evBoxOk 6 ⟨1817, 1821, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_9 :
    b5bl_07b_evBoxOk 6 ⟨1821, 1825, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_10 :
    b5bl_07b_evBoxOk 6 ⟨1825, 1829, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_11 :
    b5bl_07b_evBoxOk 6 ⟨1829, 1833, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_12 :
    b5bl_07b_evBoxOk 6 ⟨1833, 1837, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_13 :
    b5bl_07b_evBoxOk 6 ⟨1837, 1841, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_14 :
    b5bl_07b_evBoxOk 6 ⟨1841, 1845, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_15 :
    b5bl_07b_evBoxOk 6 ⟨1845, 1849, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_16 :
    b5bl_07b_evBoxOk 6 ⟨1849, 1853, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_17 :
    b5bl_07b_evBoxOk 6 ⟨1853, 1857, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_18 :
    b5bl_07b_evBoxOk 6 ⟨1857, 1861, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_19 :
    b5bl_07b_evBoxOk 6 ⟨1861, 1865, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_20 :
    b5bl_07b_evBoxOk 6 ⟨1865, 1869, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_21 :
    b5bl_07b_evBoxOk 6 ⟨1869, 1873, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_22 :
    b5bl_07b_evBoxOk 6 ⟨1873, 1877, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_23 :
    b5bl_07b_evBoxOk 6 ⟨1877, 1885, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_24 :
    b5bl_07b_evBoxOk 6 ⟨1885, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_25 :
    b5bl_07b_evBoxOk 6 ⟨1893, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_26 :
    b5bl_07b_evBoxOk 6 ⟨1901, 1909, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_27 :
    b5bl_07b_evBoxOk 6 ⟨1909, 1917, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_28 :
    b5bl_07b_evBoxOk 6 ⟨1917, 1925, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_29 :
    b5bl_07b_evBoxOk 6 ⟨1925, 1933, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_30 :
    b5bl_07b_evBoxOk 6 ⟨1933, 1941, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_31 :
    b5bl_07b_evBoxOk 6 ⟨1941, 1949, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_32 :
    b5bl_07b_evBoxOk 6 ⟨1949, 1957, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_33 :
    b5bl_07b_evBoxOk 6 ⟨1957, 1965, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_34 :
    b5bl_07b_evBoxOk 6 ⟨1965, 1973, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_35 :
    b5bl_07b_evBoxOk 6 ⟨1973, 1981, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_36 :
    b5bl_07b_evBoxOk 6 ⟨1981, 1989, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_37 :
    b5bl_07b_evBoxOk 6 ⟨1989, 1997, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_38 :
    b5bl_07b_evBoxOk 6 ⟨1997, 2005, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_39 :
    b5bl_07b_evBoxOk 6 ⟨2005, 2013, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_40 :
    b5bl_07b_evBoxOk 6 ⟨2013, 2021, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_41 :
    b5bl_07b_evBoxOk 6 ⟨2021, 2029, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_42 :
    b5bl_07b_evBoxOk 6 ⟨2029, 2037, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_43 :
    b5bl_07b_evBoxOk 6 ⟨2037, 2045, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_44 :
    b5bl_07b_evBoxOk 6 ⟨2045, 2053, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_45 :
    b5bl_07b_evBoxOk 6 ⟨2053, 2061, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_46 :
    b5bl_07b_evBoxOk 6 ⟨2061, 2069, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_47 :
    b5bl_07b_evBoxOk 6 ⟨2069, 2077, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_48 :
    b5bl_07b_evBoxOk 6 ⟨2077, 2085, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_49 :
    b5bl_07b_evBoxOk 6 ⟨2085, 2093, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_50 :
    b5bl_07b_evBoxOk 6 ⟨2093, 2101, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_51 :
    b5bl_07b_evBoxOk 6 ⟨2101, 2109, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_52 :
    b5bl_07b_evBoxOk 6 ⟨2109, 2117, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_53 :
    b5bl_07b_evBoxOk 6 ⟨2117, 2125, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_54 :
    b5bl_07b_evBoxOk 6 ⟨2125, 2133, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_55 :
    b5bl_07b_evBoxOk 6 ⟨2133, 2141, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_56 :
    b5bl_07b_evBoxOk 6 ⟨2141, 2149, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_57 :
    b5bl_07b_evBoxOk 6 ⟨2149, 2157, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_58 :
    b5bl_07b_evBoxOk 6 ⟨2157, 2165, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_59 :
    b5bl_07b_evBoxOk 6 ⟨2165, 2173, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_60 :
    b5bl_07b_evBoxOk 6 ⟨2173, 2181, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_61 :
    b5bl_07b_evBoxOk 6 ⟨2181, 2189, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_62 :
    b5bl_07b_evBoxOk 6 ⟨2189, 2197, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_63 :
    b5bl_07b_evBoxOk 6 ⟨2197, 2205, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_64 :
    b5bl_07b_evBoxOk 6 ⟨2205, 2213, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_65 :
    b5bl_07b_evBoxOk 6 ⟨2213, 2221, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_66 :
    b5bl_07b_evBoxOk 6 ⟨2221, 2229, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_67 :
    b5bl_07b_evBoxOk 6 ⟨2229, 2237, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_68 :
    b5bl_07b_evBoxOk 6 ⟨2237, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_69 :
    b5bl_07b_evBoxOk 6 ⟨2245, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_70 :
    b5bl_07b_evBoxOk 6 ⟨2253, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_71 :
    b5bl_07b_evBoxOk 6 ⟨2261, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_72 :
    b5bl_07b_evBoxOk 6 ⟨2269, 2277, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_73 :
    b5bl_07b_evBoxOk 6 ⟨2277, 2285, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_74 :
    b5bl_07b_evBoxOk 6 ⟨2285, 2293, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_75 :
    b5bl_07b_evBoxOk 6 ⟨2293, 2301, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_76 :
    b5bl_07b_evBoxOk 6 ⟨2301, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_77 :
    b5bl_07b_evBoxOk 6 ⟨2309, 2317, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_78 :
    b5bl_07b_evBoxOk 6 ⟨2317, 2325, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_79 :
    b5bl_07b_evBoxOk 6 ⟨2325, 2333, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_80 :
    b5bl_07b_evBoxOk 6 ⟨2333, 2341, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_81 :
    b5bl_07b_evBoxOk 6 ⟨2341, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_82 :
    b5bl_07b_evBoxOk 6 ⟨2349, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_83 :
    b5bl_07b_evBoxOk 6 ⟨2357, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_84 :
    b5bl_07b_evBoxOk 6 ⟨2365, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_85 :
    b5bl_07b_evBoxOk 6 ⟨2373, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_86 :
    b5bl_07b_evBoxOk 6 ⟨2381, 2389, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_87 :
    b5bl_07b_evBoxOk 6 ⟨2389, 2397, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_88 :
    b5bl_07b_evBoxOk 6 ⟨2397, 2405, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_89 :
    b5bl_07b_evBoxOk 6 ⟨2405, 2413, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_90 :
    b5bl_07b_evBoxOk 6 ⟨2413, 2417, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_91 :
    b5bl_07b_evBoxOk 6 ⟨2417, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_92 :
    b5bl_07b_evBoxOk 6 ⟨2421, 2425, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_93 :
    b5bl_07b_evBoxOk 6 ⟨2425, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_94 :
    b5bl_07b_evBoxOk 6 ⟨2429, 2433, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_95 :
    b5bl_07b_evBoxOk 6 ⟨2433, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_96 :
    b5bl_07b_evBoxOk 6 ⟨2437, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_97 :
    b5bl_07b_evBoxOk 6 ⟨2441, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_98 :
    b5bl_07b_evBoxOk 6 ⟨2445, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_99 :
    b5bl_07b_evBoxOk 6 ⟨2449, 2453, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_100 :
    b5bl_07b_evBoxOk 6 ⟨2453, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_101 :
    b5bl_07b_evBoxOk 6 ⟨2457, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_102 :
    b5bl_07b_evBoxOk 6 ⟨2461, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_103 :
    b5bl_07b_evBoxOk 6 ⟨2465, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_104 :
    b5bl_07b_evBoxOk 6 ⟨2469, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_105 :
    b5bl_07b_evBoxOk 6 ⟨2473, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_106 :
    b5bl_07b_evBoxOk 6 ⟨2477, 2481, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_107 :
    b5bl_07b_evBoxOk 6 ⟨2481, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_108 :
    b5bl_07b_evBoxOk 6 ⟨2483, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_109 :
    b5bl_07b_evBoxOk 6 ⟨2485, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_110 :
    b5bl_07b_evBoxOk 6 ⟨2487, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_111 :
    b5bl_07b_evBoxOk 6 ⟨2489, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_112 :
    b5bl_07b_evBoxOk 6 ⟨2491, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_113 :
    b5bl_07b_evBoxOk 6 ⟨2493, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_114 :
    b5bl_07b_evBoxOk 6 ⟨2495, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_115 :
    b5bl_07b_evBoxOk 6 ⟨2497, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_116 :
    b5bl_07b_evBoxOk 6 ⟨2499, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_117 :
    b5bl_07b_evBoxOk 6 ⟨2501, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_118 :
    b5bl_07b_evBoxOk 6 ⟨2503, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_119 :
    b5bl_07b_evBoxOk 6 ⟨2505, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_120 :
    b5bl_07b_evBoxOk 6 ⟨2507, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_121 :
    b5bl_07b_evBoxOk 6 ⟨2509, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_122 :
    b5bl_07b_evBoxOk 6 ⟨2511, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_123 :
    b5bl_07b_evBoxOk 6 ⟨2513, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_124 :
    b5bl_07b_evBoxOk 6 ⟨2515, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_125 :
    b5bl_07b_evBoxOk 6 ⟨2517, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_126 :
    b5bl_07b_evBoxOk 6 ⟨2519, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_127 :
    b5bl_07b_evBoxOk 6 ⟨2521, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_128 :
    b5bl_07b_evBoxOk 6 ⟨2523, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_129 :
    b5bl_07b_evBoxOk 6 ⟨2525, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_130 :
    b5bl_07b_evBoxOk 6 ⟨2527, 2529, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_131 :
    b5bl_07b_evBoxOk 6 ⟨2529, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_132 :
    b5bl_07b_evBoxOk 6 ⟨2531, 2533, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_133 :
    b5bl_07b_evBoxOk 6 ⟨2533, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_134 :
    b5bl_07b_evBoxOk 6 ⟨2535, 2537, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_135 :
    b5bl_07b_evBoxOk 6 ⟨2537, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_136 :
    b5bl_07b_evBoxOk 6 ⟨2539, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_137 :
    b5bl_07b_evBoxOk 6 ⟨2541, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_138 :
    b5bl_07b_evBoxOk 6 ⟨2543, 2547, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_139 :
    b5bl_07b_evBoxOk 6 ⟨2547, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_140 :
    b5bl_07b_evBoxOk 6 ⟨2551, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_141 :
    b5bl_07b_evBoxOk 6 ⟨2555, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_142 :
    b5bl_07b_evBoxOk 6 ⟨2559, 2563, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_143 :
    b5bl_07b_evBoxOk 6 ⟨2563, 2567, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_144 :
    b5bl_07b_evBoxOk 6 ⟨2567, 2571, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_145 :
    b5bl_07b_evBoxOk 6 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_146 :
    b5bl_07b_evBoxOk 6 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_147 :
    b5bl_07b_evBoxOk 6 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_148 :
    b5bl_07b_evBoxOk 6 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_149 :
    b5bl_07b_evBoxOk 6 ⟨2587, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_150 :
    b5bl_07b_evBoxOk 6 ⟨2591, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_151 :
    b5bl_07b_evBoxOk 6 ⟨2595, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_152 :
    b5bl_07b_evBoxOk 6 ⟨2599, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_153 :
    b5bl_07b_evBoxOk 6 ⟨2603, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_154 :
    b5bl_07b_evBoxOk 6 ⟨2607, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_155 :
    b5bl_07b_evBoxOk 6 ⟨2611, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_156 :
    b5bl_07b_evBoxOk 6 ⟨2615, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_157 :
    b5bl_07b_evBoxOk 6 ⟨2619, 2627, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_158 :
    b5bl_07b_evBoxOk 6 ⟨2627, 2635, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_159 :
    b5bl_07b_evBoxOk 6 ⟨2635, 2643, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_160 :
    b5bl_07b_evBoxOk 6 ⟨2643, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_161 :
    b5bl_07b_evBoxOk 6 ⟨2651, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_162 :
    b5bl_07b_evBoxOk 6 ⟨2659, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_163 :
    b5bl_07b_evBoxOk 6 ⟨2667, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_164 :
    b5bl_07b_evBoxOk 6 ⟨2675, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_165 :
    b5bl_07b_evBoxOk 6 ⟨2683, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_166 :
    b5bl_07b_evBoxOk 6 ⟨2691, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_167 :
    b5bl_07b_evBoxOk 6 ⟨2699, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_168 :
    b5bl_07b_evBoxOk 6 ⟨2707, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_169 :
    b5bl_07b_evBoxOk 6 ⟨2715, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_170 :
    b5bl_07b_evBoxOk 6 ⟨2723, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_171 :
    b5bl_07b_evBoxOk 6 ⟨2731, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_172 :
    b5bl_07b_evBoxOk 6 ⟨2739, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_173 :
    b5bl_07b_evBoxOk 6 ⟨2747, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_174 :
    b5bl_07b_evBoxOk 6 ⟨2755, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_175 :
    b5bl_07b_evBoxOk 6 ⟨2763, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_176 :
    b5bl_07b_evBoxOk 6 ⟨2771, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_177 :
    b5bl_07b_evBoxOk 6 ⟨2779, 2787, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_178 :
    b5bl_07b_evBoxOk 6 ⟨2787, 2795, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_179 :
    b5bl_07b_evBoxOk 6 ⟨2795, 2803, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_180 :
    b5bl_07b_evBoxOk 6 ⟨2803, 2811, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_181 :
    b5bl_07b_evBoxOk 6 ⟨2811, 2819, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_182 :
    b5bl_07b_evBoxOk 6 ⟨2819, 2827, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_183 :
    b5bl_07b_evBoxOk 6 ⟨2827, 2835, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_184 :
    b5bl_07b_evBoxOk 6 ⟨2835, 2843, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_185 :
    b5bl_07b_evBoxOk 6 ⟨2843, 2851, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_186 :
    b5bl_07b_evBoxOk 6 ⟨2851, 2867, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_187 :
    b5bl_07b_evBoxOk 6 ⟨2867, 2883, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_188 :
    b5bl_07b_evBoxOk 6 ⟨2883, 2899, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_189 :
    b5bl_07b_evBoxOk 6 ⟨2899, 2915, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_190 :
    b5bl_07b_evBoxOk 6 ⟨2915, 2931, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_191 :
    b5bl_07b_evBoxOk 6 ⟨2931, 2947, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_192 :
    b5bl_07b_evBoxOk 6 ⟨2947, 2963, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_193 :
    b5bl_07b_evBoxOk 6 ⟨2963, 2979, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_194 :
    b5bl_07b_evBoxOk 6 ⟨2979, 2995, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_195 :
    b5bl_07b_evBoxOk 6 ⟨2995, 3011, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_196 :
    b5bl_07b_evBoxOk 6 ⟨3011, 3027, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_197 :
    b5bl_07b_evBoxOk 6 ⟨3027, 3043, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_198 :
    b5bl_07b_evBoxOk 6 ⟨3043, 3059, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_199 :
    b5bl_07b_evBoxOk 6 ⟨3059, 3075, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_200 :
    b5bl_07b_evBoxOk 6 ⟨3075, 3091, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_201 :
    b5bl_07b_evBoxOk 6 ⟨3091, 3107, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_202 :
    b5bl_07b_evBoxOk 6 ⟨3107, 3123, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_203 :
    b5bl_07b_evBoxOk 6 ⟨3123, 3139, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_204 :
    b5bl_07b_evBoxOk 6 ⟨3139, 3155, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_205 :
    b5bl_07b_evBoxOk 6 ⟨3155, 3171, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_206 :
    b5bl_07b_evBoxOk 6 ⟨3171, 3187, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_207 :
    b5bl_07b_evBoxOk 6 ⟨3187, 3203, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_208 :
    b5bl_07b_evBoxOk 6 ⟨3203, 3219, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_209 :
    b5bl_07b_evBoxOk 6 ⟨3219, 3235, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_210 :
    b5bl_07b_evBoxOk 6 ⟨3235, 3251, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_211 :
    b5bl_07b_evBoxOk 6 ⟨3251, 3267, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_212 :
    b5bl_07b_evBoxOk 6 ⟨3267, 3283, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_213 :
    b5bl_07b_evBoxOk 6 ⟨3283, 3299, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_214 :
    b5bl_07b_evBoxOk 6 ⟨3299, 3315, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_215 :
    b5bl_07b_evBoxOk 6 ⟨3315, 3331, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_216 :
    b5bl_07b_evBoxOk 6 ⟨3331, 3347, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_217 :
    b5bl_07b_evBoxOk 6 ⟨3347, 3363, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_218 :
    b5bl_07b_evBoxOk 6 ⟨3363, 3379, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_219 :
    b5bl_07b_evBoxOk 6 ⟨3379, 3395, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_220 :
    b5bl_07b_evBoxOk 6 ⟨3395, 3411, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_221 :
    b5bl_07b_evBoxOk 6 ⟨3411, 3427, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_222 :
    b5bl_07b_evBoxOk 6 ⟨3427, 3443, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_223 :
    b5bl_07b_evBoxOk 6 ⟨3443, 3459, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_224 :
    b5bl_07b_evBoxOk 6 ⟨3459, 3475, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_225 :
    b5bl_07b_evBoxOk 6 ⟨3475, 3491, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_226 :
    b5bl_07b_evBoxOk 6 ⟨3491, 3523, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_227 :
    b5bl_07b_evBoxOk 6 ⟨3523, 3555, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_228 :
    b5bl_07b_evBoxOk 6 ⟨3555, 3587, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_229 :
    b5bl_07b_evBoxOk 6 ⟨3587, 3619, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_230 :
    b5bl_07b_evBoxOk 6 ⟨3619, 3651, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_231 :
    b5bl_07b_evBoxOk 6 ⟨3651, 3683, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_232 :
    b5bl_07b_evBoxOk 6 ⟨3683, 3715, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_233 :
    b5bl_07b_evBoxOk 6 ⟨3715, 3747, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_234 :
    b5bl_07b_evBoxOk 6 ⟨3747, 3779, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_235 :
    b5bl_07b_evBoxOk 6 ⟨3779, 3811, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_236 :
    b5bl_07b_evBoxOk 6 ⟨3811, 3843, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_237 :
    b5bl_07b_evBoxOk 6 ⟨3843, 3875, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_238 :
    b5bl_07b_evBoxOk 6 ⟨3875, 3907, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_239 :
    b5bl_07b_evBoxOk 6 ⟨3907, 3939, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_240 :
    b5bl_07b_evBoxOk 6 ⟨3939, 3971, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_241 :
    b5bl_07b_evBoxOk 6 ⟨3971, 4003, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_242 :
    b5bl_07b_evBoxOk 6 ⟨4003, 4035, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_243 :
    b5bl_07b_evBoxOk 6 ⟨4035, 4067, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_244 :
    b5bl_07b_evBoxOk 6 ⟨4067, 4099, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_245 :
    b5bl_07b_evBoxOk 6 ⟨4099, 4131, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_246 :
    b5bl_07b_evBoxOk 6 ⟨4131, 4163, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_247 :
    b5bl_07b_evBoxOk 6 ⟨4163, 4195, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_248 :
    b5bl_07b_evBoxOk 6 ⟨4195, 4227, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_249 :
    b5bl_07b_evBoxOk 6 ⟨4227, 4259, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_250 :
    b5bl_07b_evBoxOk 6 ⟨4259, 4291, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_251 :
    b5bl_07b_evBoxOk 6 ⟨4291, 4323, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_252 :
    b5bl_07b_evBoxOk 6 ⟨4323, 4355, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_253 :
    b5bl_07b_evBoxOk 6 ⟨4355, 4419, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_254 :
    b5bl_07b_evBoxOk 6 ⟨4419, 4483, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_255 :
    b5bl_07b_evBoxOk 6 ⟨4483, 4547, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_256 :
    b5bl_07b_evBoxOk 6 ⟨4547, 4611, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_257 :
    b5bl_07b_evBoxOk 6 ⟨4611, 4675, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_258 :
    b5bl_07b_evBoxOk 6 ⟨4675, 4739, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_259 :
    b5bl_07b_evBoxOk 6 ⟨4739, 4803, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_260 :
    b5bl_07b_evBoxOk 6 ⟨4803, 4867, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_261 :
    b5bl_07b_evBoxOk 6 ⟨4867, 4931, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_262 :
    b5bl_07b_evBoxOk 6 ⟨4931, 4995, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_263 :
    b5bl_07b_evBoxOk 6 ⟨4995, 5059, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_264 :
    b5bl_07b_evBoxOk 6 ⟨5059, 5123, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_265 :
    b5bl_07b_evBoxOk 6 ⟨5123, 5187, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_266 :
    b5bl_07b_evBoxOk 6 ⟨5187, 5251, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_267 :
    b5bl_07b_evBoxOk 6 ⟨5251, 5315, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_268 :
    b5bl_07b_evBoxOk 6 ⟨5315, 5379, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_269 :
    b5bl_07b_evBoxOk 6 ⟨5379, 5443, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_270 :
    b5bl_07b_evBoxOk 6 ⟨5443, 5507, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_271 :
    b5bl_07b_evBoxOk 6 ⟨5507, 5571, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_272 :
    b5bl_07b_evBoxOk 6 ⟨5571, 5635, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_273 :
    b5bl_07b_evBoxOk 6 ⟨5635, 5699, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_274 :
    b5bl_07b_evBoxOk 6 ⟨5699, 5763, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_275 :
    b5bl_07b_evBoxOk 6 ⟨5763, 5891, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_276 :
    b5bl_07b_evBoxOk 6 ⟨5891, 6019, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_277 :
    b5bl_07b_evBoxOk 6 ⟨6019, 6147, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_278 :
    b5bl_07b_evBoxOk 6 ⟨6147, 6275, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_279 :
    b5bl_07b_evBoxOk 6 ⟨6275, 6403, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_280 :
    b5bl_07b_evBoxOk 6 ⟨6403, 6531, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_281 :
    b5bl_07b_evBoxOk 6 ⟨6531, 6659, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_282 :
    b5bl_07b_evBoxOk 6 ⟨6659, 6787, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_283 :
    b5bl_07b_evBoxOk 6 ⟨6787, 6915, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_284 :
    b5bl_07b_evBoxOk 6 ⟨6915, 7043, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_285 :
    b5bl_07b_evBoxOk 6 ⟨7043, 7171, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_286 :
    b5bl_07b_evBoxOk 6 ⟨7171, 7299, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_287 :
    b5bl_07b_evBoxOk 6 ⟨7299, 7427, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_288 :
    b5bl_07b_evBoxOk 6 ⟨7427, 7555, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_289 :
    b5bl_07b_evBoxOk 6 ⟨7555, 7683, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_290 :
    b5bl_07b_evBoxOk 6 ⟨7683, 7811, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_291 :
    b5bl_07b_evBoxOk 6 ⟨7811, 7939, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_292 :
    b5bl_07b_evBoxOk 6 ⟨7939, 8067, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_293 :
    b5bl_07b_evBoxOk 6 ⟨8067, 8195, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_294 :
    b5bl_07b_evBoxOk 6 ⟨8195, 8323, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_295 :
    b5bl_07b_evBoxOk 6 ⟨8323, 8451, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_296 :
    b5bl_07b_evBoxOk 6 ⟨8451, 8579, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_297 :
    b5bl_07b_evBoxOk 6 ⟨8579, 8835, 256, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_298 :
    b5bl_07b_evBoxOk 6 ⟨8835, 9091, 256, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_299 :
    b5bl_07b_evBoxOk 6 ⟨9091, 9347, 256, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_300 :
    b5bl_07b_evBoxOk 6 ⟨9347, 9603, 256, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_301 :
    b5bl_07b_evBoxOk 6 ⟨9603, 9859, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_302 :
    b5bl_07b_evBoxOk 6 ⟨9859, 10115, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_303 :
    b5bl_07b_evBoxOk 6 ⟨10115, 10371, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_304 :
    b5bl_07b_evBoxOk 6 ⟨10371, 10627, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_305 :
    b5bl_07b_evBoxOk 6 ⟨10627, 10883, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_306 :
    b5bl_07b_evBoxOk 6 ⟨10883, 11139, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_307 :
    b5bl_07b_evBoxOk 6 ⟨11139, 11395, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_308 :
    b5bl_07b_evBoxOk 6 ⟨11395, 11651, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_309 :
    b5bl_07b_evBoxOk 6 ⟨11651, 11907, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_310 :
    b5bl_07b_evBoxOk 6 ⟨11907, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5bl_07b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      2173 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      7 1 (b5bl_07b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_59 <|
  hr
private theorem b5bl_07b_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      2507 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      2173 256 (b5bl_07b_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_119 <|
  hr
private theorem b5bl_07b_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      2803 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      2507 256 (b5bl_07b_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_179 <|
  hr
private theorem b5bl_07b_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      3939 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      2803 256 (b5bl_07b_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_239 <|
  hr
private theorem b5bl_07b_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      9347 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      3939 256 (b5bl_07b_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_299 <|
  hr
private theorem b5bl_07b_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      9347 256 b5bl_07b_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_ev6_310 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5bl_07b_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_m11 b5bl_07b_m12 b5bl_07b_m22
      b5bl_07b_m11Col b5bl_07b_m12Col b5bl_07b_m22Col
      b5bl_07b_hsI b5bl_07b_hσI b5bl_07b_heI
      6 48 1
      7 1 b5bl_07b_ev6_boxes = true :=
  b5bl_07b_ev6_ok_s0 <|
  b5bl_07b_ev6_ok_s1 <|
  b5bl_07b_ev6_ok_s2 <|
  b5bl_07b_ev6_ok_s3 <|
  b5bl_07b_ev6_ok_s4 <|
  b5bl_07b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
