/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR02Core

/-!
# Mixed Even Chunk 3 for `[0.5177,0.5184]x[1.377833,1.37925]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b5ar_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_02_ev6_0 :
    b5ar_02_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_1 :
    b5ar_02_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_2 :
    b5ar_02_evBoxOk 6 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_3 :
    b5ar_02_evBoxOk 6 ⟨1797, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_4 :
    b5ar_02_evBoxOk 6 ⟨1801, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_5 :
    b5ar_02_evBoxOk 6 ⟨1805, 1809, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_6 :
    b5ar_02_evBoxOk 6 ⟨1809, 1813, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_7 :
    b5ar_02_evBoxOk 6 ⟨1813, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_8 :
    b5ar_02_evBoxOk 6 ⟨1817, 1821, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_9 :
    b5ar_02_evBoxOk 6 ⟨1821, 1825, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_10 :
    b5ar_02_evBoxOk 6 ⟨1825, 1829, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_11 :
    b5ar_02_evBoxOk 6 ⟨1829, 1837, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_12 :
    b5ar_02_evBoxOk 6 ⟨1837, 1845, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_13 :
    b5ar_02_evBoxOk 6 ⟨1845, 1853, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_14 :
    b5ar_02_evBoxOk 6 ⟨1853, 1861, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_15 :
    b5ar_02_evBoxOk 6 ⟨1861, 1869, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_16 :
    b5ar_02_evBoxOk 6 ⟨1869, 1877, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_17 :
    b5ar_02_evBoxOk 6 ⟨1877, 1885, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_18 :
    b5ar_02_evBoxOk 6 ⟨1885, 1893, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_19 :
    b5ar_02_evBoxOk 6 ⟨1893, 1901, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_20 :
    b5ar_02_evBoxOk 6 ⟨1901, 1909, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_21 :
    b5ar_02_evBoxOk 6 ⟨1909, 1917, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_22 :
    b5ar_02_evBoxOk 6 ⟨1917, 1925, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_23 :
    b5ar_02_evBoxOk 6 ⟨1925, 1933, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_24 :
    b5ar_02_evBoxOk 6 ⟨1933, 1941, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_25 :
    b5ar_02_evBoxOk 6 ⟨1941, 1949, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_26 :
    b5ar_02_evBoxOk 6 ⟨1949, 1957, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_27 :
    b5ar_02_evBoxOk 6 ⟨1957, 1965, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_28 :
    b5ar_02_evBoxOk 6 ⟨1965, 1973, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_29 :
    b5ar_02_evBoxOk 6 ⟨1973, 1981, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_30 :
    b5ar_02_evBoxOk 6 ⟨1981, 1989, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_31 :
    b5ar_02_evBoxOk 6 ⟨1989, 1997, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_32 :
    b5ar_02_evBoxOk 6 ⟨1997, 2005, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_33 :
    b5ar_02_evBoxOk 6 ⟨2005, 2013, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_34 :
    b5ar_02_evBoxOk 6 ⟨2013, 2021, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_35 :
    b5ar_02_evBoxOk 6 ⟨2021, 2029, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_36 :
    b5ar_02_evBoxOk 6 ⟨2029, 2037, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_37 :
    b5ar_02_evBoxOk 6 ⟨2037, 2045, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_38 :
    b5ar_02_evBoxOk 6 ⟨2045, 2053, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_39 :
    b5ar_02_evBoxOk 6 ⟨2053, 2061, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_40 :
    b5ar_02_evBoxOk 6 ⟨2061, 2069, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_41 :
    b5ar_02_evBoxOk 6 ⟨2069, 2077, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_42 :
    b5ar_02_evBoxOk 6 ⟨2077, 2085, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_43 :
    b5ar_02_evBoxOk 6 ⟨2085, 2093, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_44 :
    b5ar_02_evBoxOk 6 ⟨2093, 2101, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_45 :
    b5ar_02_evBoxOk 6 ⟨2101, 2109, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_46 :
    b5ar_02_evBoxOk 6 ⟨2109, 2117, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_47 :
    b5ar_02_evBoxOk 6 ⟨2117, 2125, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_48 :
    b5ar_02_evBoxOk 6 ⟨2125, 2133, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_49 :
    b5ar_02_evBoxOk 6 ⟨2133, 2141, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_50 :
    b5ar_02_evBoxOk 6 ⟨2141, 2149, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_51 :
    b5ar_02_evBoxOk 6 ⟨2149, 2157, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_52 :
    b5ar_02_evBoxOk 6 ⟨2157, 2165, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_53 :
    b5ar_02_evBoxOk 6 ⟨2165, 2173, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_54 :
    b5ar_02_evBoxOk 6 ⟨2173, 2181, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_55 :
    b5ar_02_evBoxOk 6 ⟨2181, 2189, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_56 :
    b5ar_02_evBoxOk 6 ⟨2189, 2197, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_57 :
    b5ar_02_evBoxOk 6 ⟨2197, 2205, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_58 :
    b5ar_02_evBoxOk 6 ⟨2205, 2213, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_59 :
    b5ar_02_evBoxOk 6 ⟨2213, 2221, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_60 :
    b5ar_02_evBoxOk 6 ⟨2221, 2229, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_61 :
    b5ar_02_evBoxOk 6 ⟨2229, 2237, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_62 :
    b5ar_02_evBoxOk 6 ⟨2237, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_63 :
    b5ar_02_evBoxOk 6 ⟨2245, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_64 :
    b5ar_02_evBoxOk 6 ⟨2253, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_65 :
    b5ar_02_evBoxOk 6 ⟨2261, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_66 :
    b5ar_02_evBoxOk 6 ⟨2269, 2277, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_67 :
    b5ar_02_evBoxOk 6 ⟨2277, 2285, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_68 :
    b5ar_02_evBoxOk 6 ⟨2285, 2293, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_69 :
    b5ar_02_evBoxOk 6 ⟨2293, 2301, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_70 :
    b5ar_02_evBoxOk 6 ⟨2301, 2309, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_71 :
    b5ar_02_evBoxOk 6 ⟨2309, 2317, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_72 :
    b5ar_02_evBoxOk 6 ⟨2317, 2325, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_73 :
    b5ar_02_evBoxOk 6 ⟨2325, 2333, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_74 :
    b5ar_02_evBoxOk 6 ⟨2333, 2341, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_75 :
    b5ar_02_evBoxOk 6 ⟨2341, 2349, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_76 :
    b5ar_02_evBoxOk 6 ⟨2349, 2357, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_77 :
    b5ar_02_evBoxOk 6 ⟨2357, 2365, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_78 :
    b5ar_02_evBoxOk 6 ⟨2365, 2373, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_79 :
    b5ar_02_evBoxOk 6 ⟨2373, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_80 :
    b5ar_02_evBoxOk 6 ⟨2381, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_81 :
    b5ar_02_evBoxOk 6 ⟨2389, 2397, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_82 :
    b5ar_02_evBoxOk 6 ⟨2397, 2405, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_83 :
    b5ar_02_evBoxOk 6 ⟨2405, 2413, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_84 :
    b5ar_02_evBoxOk 6 ⟨2413, 2417, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_85 :
    b5ar_02_evBoxOk 6 ⟨2417, 2421, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_86 :
    b5ar_02_evBoxOk 6 ⟨2421, 2425, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_87 :
    b5ar_02_evBoxOk 6 ⟨2425, 2429, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_88 :
    b5ar_02_evBoxOk 6 ⟨2429, 2433, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_89 :
    b5ar_02_evBoxOk 6 ⟨2433, 2437, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_90 :
    b5ar_02_evBoxOk 6 ⟨2437, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_91 :
    b5ar_02_evBoxOk 6 ⟨2441, 2445, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_92 :
    b5ar_02_evBoxOk 6 ⟨2445, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_93 :
    b5ar_02_evBoxOk 6 ⟨2449, 2453, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_94 :
    b5ar_02_evBoxOk 6 ⟨2453, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_95 :
    b5ar_02_evBoxOk 6 ⟨2457, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_96 :
    b5ar_02_evBoxOk 6 ⟨2461, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_97 :
    b5ar_02_evBoxOk 6 ⟨2465, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_98 :
    b5ar_02_evBoxOk 6 ⟨2469, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_99 :
    b5ar_02_evBoxOk 6 ⟨2473, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_100 :
    b5ar_02_evBoxOk 6 ⟨2477, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_101 :
    b5ar_02_evBoxOk 6 ⟨2481, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_102 :
    b5ar_02_evBoxOk 6 ⟨2485, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_103 :
    b5ar_02_evBoxOk 6 ⟨2489, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_104 :
    b5ar_02_evBoxOk 6 ⟨2493, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_105 :
    b5ar_02_evBoxOk 6 ⟨2497, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_106 :
    b5ar_02_evBoxOk 6 ⟨2501, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_107 :
    b5ar_02_evBoxOk 6 ⟨2505, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_108 :
    b5ar_02_evBoxOk 6 ⟨2509, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_109 :
    b5ar_02_evBoxOk 6 ⟨2513, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_110 :
    b5ar_02_evBoxOk 6 ⟨2517, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_111 :
    b5ar_02_evBoxOk 6 ⟨2521, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_112 :
    b5ar_02_evBoxOk 6 ⟨2525, 2529, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_113 :
    b5ar_02_evBoxOk 6 ⟨2529, 2533, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_114 :
    b5ar_02_evBoxOk 6 ⟨2533, 2537, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_115 :
    b5ar_02_evBoxOk 6 ⟨2537, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_116 :
    b5ar_02_evBoxOk 6 ⟨2541, 2545, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_117 :
    b5ar_02_evBoxOk 6 ⟨2545, 2549, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_118 :
    b5ar_02_evBoxOk 6 ⟨2549, 2553, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_119 :
    b5ar_02_evBoxOk 6 ⟨2553, 2557, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_120 :
    b5ar_02_evBoxOk 6 ⟨2557, 2561, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_121 :
    b5ar_02_evBoxOk 6 ⟨2561, 2565, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_122 :
    b5ar_02_evBoxOk 6 ⟨2565, 2569, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_123 :
    b5ar_02_evBoxOk 6 ⟨2569, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_124 :
    b5ar_02_evBoxOk 6 ⟨2573, 2577, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_125 :
    b5ar_02_evBoxOk 6 ⟨2577, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_126 :
    b5ar_02_evBoxOk 6 ⟨2581, 2585, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_127 :
    b5ar_02_evBoxOk 6 ⟨2585, 2589, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_128 :
    b5ar_02_evBoxOk 6 ⟨2589, 2597, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_129 :
    b5ar_02_evBoxOk 6 ⟨2597, 2605, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_130 :
    b5ar_02_evBoxOk 6 ⟨2605, 2613, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_131 :
    b5ar_02_evBoxOk 6 ⟨2613, 2621, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_132 :
    b5ar_02_evBoxOk 6 ⟨2621, 2629, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_133 :
    b5ar_02_evBoxOk 6 ⟨2629, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_134 :
    b5ar_02_evBoxOk 6 ⟨2637, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_135 :
    b5ar_02_evBoxOk 6 ⟨2645, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_136 :
    b5ar_02_evBoxOk 6 ⟨2653, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_137 :
    b5ar_02_evBoxOk 6 ⟨2661, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_138 :
    b5ar_02_evBoxOk 6 ⟨2669, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_139 :
    b5ar_02_evBoxOk 6 ⟨2677, 2685, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_140 :
    b5ar_02_evBoxOk 6 ⟨2685, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_141 :
    b5ar_02_evBoxOk 6 ⟨2693, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_142 :
    b5ar_02_evBoxOk 6 ⟨2701, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_143 :
    b5ar_02_evBoxOk 6 ⟨2709, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_144 :
    b5ar_02_evBoxOk 6 ⟨2717, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_145 :
    b5ar_02_evBoxOk 6 ⟨2725, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_146 :
    b5ar_02_evBoxOk 6 ⟨2733, 2741, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_147 :
    b5ar_02_evBoxOk 6 ⟨2741, 2749, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_148 :
    b5ar_02_evBoxOk 6 ⟨2749, 2757, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_149 :
    b5ar_02_evBoxOk 6 ⟨2757, 2765, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_150 :
    b5ar_02_evBoxOk 6 ⟨2765, 2773, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_151 :
    b5ar_02_evBoxOk 6 ⟨2773, 2781, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_152 :
    b5ar_02_evBoxOk 6 ⟨2781, 2789, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_153 :
    b5ar_02_evBoxOk 6 ⟨2789, 2805, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_154 :
    b5ar_02_evBoxOk 6 ⟨2805, 2821, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_155 :
    b5ar_02_evBoxOk 6 ⟨2821, 2837, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_156 :
    b5ar_02_evBoxOk 6 ⟨2837, 2853, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_157 :
    b5ar_02_evBoxOk 6 ⟨2853, 2869, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_158 :
    b5ar_02_evBoxOk 6 ⟨2869, 2885, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_159 :
    b5ar_02_evBoxOk 6 ⟨2885, 2901, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_160 :
    b5ar_02_evBoxOk 6 ⟨2901, 2917, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_161 :
    b5ar_02_evBoxOk 6 ⟨2917, 2933, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_162 :
    b5ar_02_evBoxOk 6 ⟨2933, 2949, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_163 :
    b5ar_02_evBoxOk 6 ⟨2949, 2965, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_164 :
    b5ar_02_evBoxOk 6 ⟨2965, 2981, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_165 :
    b5ar_02_evBoxOk 6 ⟨2981, 2997, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_166 :
    b5ar_02_evBoxOk 6 ⟨2997, 3013, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_167 :
    b5ar_02_evBoxOk 6 ⟨3013, 3029, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_168 :
    b5ar_02_evBoxOk 6 ⟨3029, 3045, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_169 :
    b5ar_02_evBoxOk 6 ⟨3045, 3061, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_170 :
    b5ar_02_evBoxOk 6 ⟨3061, 3077, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_171 :
    b5ar_02_evBoxOk 6 ⟨3077, 3093, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_172 :
    b5ar_02_evBoxOk 6 ⟨3093, 3109, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_173 :
    b5ar_02_evBoxOk 6 ⟨3109, 3125, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_174 :
    b5ar_02_evBoxOk 6 ⟨3125, 3141, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_175 :
    b5ar_02_evBoxOk 6 ⟨3141, 3157, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_176 :
    b5ar_02_evBoxOk 6 ⟨3157, 3173, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_177 :
    b5ar_02_evBoxOk 6 ⟨3173, 3189, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_178 :
    b5ar_02_evBoxOk 6 ⟨3189, 3205, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_179 :
    b5ar_02_evBoxOk 6 ⟨3205, 3221, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_180 :
    b5ar_02_evBoxOk 6 ⟨3221, 3237, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_181 :
    b5ar_02_evBoxOk 6 ⟨3237, 3253, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_182 :
    b5ar_02_evBoxOk 6 ⟨3253, 3269, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_183 :
    b5ar_02_evBoxOk 6 ⟨3269, 3285, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_184 :
    b5ar_02_evBoxOk 6 ⟨3285, 3301, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_185 :
    b5ar_02_evBoxOk 6 ⟨3301, 3317, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_186 :
    b5ar_02_evBoxOk 6 ⟨3317, 3333, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_187 :
    b5ar_02_evBoxOk 6 ⟨3333, 3349, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_188 :
    b5ar_02_evBoxOk 6 ⟨3349, 3365, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_189 :
    b5ar_02_evBoxOk 6 ⟨3365, 3381, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_190 :
    b5ar_02_evBoxOk 6 ⟨3381, 3397, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_191 :
    b5ar_02_evBoxOk 6 ⟨3397, 3413, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_192 :
    b5ar_02_evBoxOk 6 ⟨3413, 3429, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_193 :
    b5ar_02_evBoxOk 6 ⟨3429, 3445, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_194 :
    b5ar_02_evBoxOk 6 ⟨3445, 3461, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_195 :
    b5ar_02_evBoxOk 6 ⟨3461, 3493, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_196 :
    b5ar_02_evBoxOk 6 ⟨3493, 3525, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_197 :
    b5ar_02_evBoxOk 6 ⟨3525, 3557, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_198 :
    b5ar_02_evBoxOk 6 ⟨3557, 3589, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_199 :
    b5ar_02_evBoxOk 6 ⟨3589, 3621, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_200 :
    b5ar_02_evBoxOk 6 ⟨3621, 3653, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_201 :
    b5ar_02_evBoxOk 6 ⟨3653, 3685, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_202 :
    b5ar_02_evBoxOk 6 ⟨3685, 3717, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_203 :
    b5ar_02_evBoxOk 6 ⟨3717, 3749, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_204 :
    b5ar_02_evBoxOk 6 ⟨3749, 3781, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_205 :
    b5ar_02_evBoxOk 6 ⟨3781, 3813, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_206 :
    b5ar_02_evBoxOk 6 ⟨3813, 3845, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_207 :
    b5ar_02_evBoxOk 6 ⟨3845, 3877, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_208 :
    b5ar_02_evBoxOk 6 ⟨3877, 3909, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_209 :
    b5ar_02_evBoxOk 6 ⟨3909, 3941, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_210 :
    b5ar_02_evBoxOk 6 ⟨3941, 3973, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_211 :
    b5ar_02_evBoxOk 6 ⟨3973, 4005, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_212 :
    b5ar_02_evBoxOk 6 ⟨4005, 4037, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_213 :
    b5ar_02_evBoxOk 6 ⟨4037, 4069, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_214 :
    b5ar_02_evBoxOk 6 ⟨4069, 4101, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_215 :
    b5ar_02_evBoxOk 6 ⟨4101, 4133, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_216 :
    b5ar_02_evBoxOk 6 ⟨4133, 4165, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_217 :
    b5ar_02_evBoxOk 6 ⟨4165, 4197, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_218 :
    b5ar_02_evBoxOk 6 ⟨4197, 4229, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_219 :
    b5ar_02_evBoxOk 6 ⟨4229, 4261, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_220 :
    b5ar_02_evBoxOk 6 ⟨4261, 4293, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_221 :
    b5ar_02_evBoxOk 6 ⟨4293, 4325, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_222 :
    b5ar_02_evBoxOk 6 ⟨4325, 4357, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_223 :
    b5ar_02_evBoxOk 6 ⟨4357, 4421, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_224 :
    b5ar_02_evBoxOk 6 ⟨4421, 4485, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_225 :
    b5ar_02_evBoxOk 6 ⟨4485, 4549, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_226 :
    b5ar_02_evBoxOk 6 ⟨4549, 4613, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_227 :
    b5ar_02_evBoxOk 6 ⟨4613, 4677, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_228 :
    b5ar_02_evBoxOk 6 ⟨4677, 4741, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_229 :
    b5ar_02_evBoxOk 6 ⟨4741, 4805, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_230 :
    b5ar_02_evBoxOk 6 ⟨4805, 4869, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_231 :
    b5ar_02_evBoxOk 6 ⟨4869, 4933, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_232 :
    b5ar_02_evBoxOk 6 ⟨4933, 4997, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_233 :
    b5ar_02_evBoxOk 6 ⟨4997, 5061, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_234 :
    b5ar_02_evBoxOk 6 ⟨5061, 5125, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_235 :
    b5ar_02_evBoxOk 6 ⟨5125, 5189, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_236 :
    b5ar_02_evBoxOk 6 ⟨5189, 5253, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_237 :
    b5ar_02_evBoxOk 6 ⟨5253, 5317, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_238 :
    b5ar_02_evBoxOk 6 ⟨5317, 5381, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_239 :
    b5ar_02_evBoxOk 6 ⟨5381, 5445, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_240 :
    b5ar_02_evBoxOk 6 ⟨5445, 5509, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_241 :
    b5ar_02_evBoxOk 6 ⟨5509, 5573, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_242 :
    b5ar_02_evBoxOk 6 ⟨5573, 5637, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_243 :
    b5ar_02_evBoxOk 6 ⟨5637, 5701, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_244 :
    b5ar_02_evBoxOk 6 ⟨5701, 5829, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_245 :
    b5ar_02_evBoxOk 6 ⟨5829, 5957, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_246 :
    b5ar_02_evBoxOk 6 ⟨5957, 6085, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_247 :
    b5ar_02_evBoxOk 6 ⟨6085, 6213, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_248 :
    b5ar_02_evBoxOk 6 ⟨6213, 6341, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_249 :
    b5ar_02_evBoxOk 6 ⟨6341, 6469, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_250 :
    b5ar_02_evBoxOk 6 ⟨6469, 6597, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_251 :
    b5ar_02_evBoxOk 6 ⟨6597, 6725, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_252 :
    b5ar_02_evBoxOk 6 ⟨6725, 6853, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_253 :
    b5ar_02_evBoxOk 6 ⟨6853, 6981, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_254 :
    b5ar_02_evBoxOk 6 ⟨6981, 7109, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_255 :
    b5ar_02_evBoxOk 6 ⟨7109, 7237, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_256 :
    b5ar_02_evBoxOk 6 ⟨7237, 7365, 256, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_257 :
    b5ar_02_evBoxOk 6 ⟨7365, 7493, 256, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_258 :
    b5ar_02_evBoxOk 6 ⟨7493, 7621, 256, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_259 :
    b5ar_02_evBoxOk 6 ⟨7621, 7749, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_260 :
    b5ar_02_evBoxOk 6 ⟨7749, 7877, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_261 :
    b5ar_02_evBoxOk 6 ⟨7877, 8005, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_262 :
    b5ar_02_evBoxOk 6 ⟨8005, 8133, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_263 :
    b5ar_02_evBoxOk 6 ⟨8133, 8261, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_264 :
    b5ar_02_evBoxOk 6 ⟨8261, 8517, 256, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_265 :
    b5ar_02_evBoxOk 6 ⟨8517, 8773, 256, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_266 :
    b5ar_02_evBoxOk 6 ⟨8773, 9029, 256, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_267 :
    b5ar_02_evBoxOk 6 ⟨9029, 9285, 256, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_268 :
    b5ar_02_evBoxOk 6 ⟨9285, 9541, 256, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_269 :
    b5ar_02_evBoxOk 6 ⟨9541, 9797, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_270 :
    b5ar_02_evBoxOk 6 ⟨9797, 10053, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_271 :
    b5ar_02_evBoxOk 6 ⟨10053, 10309, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_272 :
    b5ar_02_evBoxOk 6 ⟨10309, 10565, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_273 :
    b5ar_02_evBoxOk 6 ⟨10565, 10821, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_274 :
    b5ar_02_evBoxOk 6 ⟨10821, 11077, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_275 :
    b5ar_02_evBoxOk 6 ⟨11077, 11333, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_276 :
    b5ar_02_evBoxOk 6 ⟨11333, 11589, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_277 :
    b5ar_02_evBoxOk 6 ⟨11589, 11845, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_278 :
    b5ar_02_evBoxOk 6 ⟨23690, 24133, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_279 :
    b5ar_02_evBoxOk 6 ⟨24133, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5ar_02_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_02_m11 b5ar_02_m12 b5ar_02_m22
      b5ar_02_m11Col b5ar_02_m12Col b5ar_02_m22Col
      b5ar_02_hsI b5ar_02_hσI b5ar_02_heI
      6 48 1
      2221 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_02_m11 b5ar_02_m12 b5ar_02_m22
      b5ar_02_m11Col b5ar_02_m12Col b5ar_02_m22Col
      b5ar_02_hsI b5ar_02_hσI b5ar_02_heI
      6 48 1
      7 1 (b5ar_02_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_59 <|
  hr
private theorem b5ar_02_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_02_m11 b5ar_02_m12 b5ar_02_m22
      b5ar_02_m11Col b5ar_02_m12Col b5ar_02_m22Col
      b5ar_02_hsI b5ar_02_hσI b5ar_02_heI
      6 48 1
      2557 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_02_m11 b5ar_02_m12 b5ar_02_m22
      b5ar_02_m11Col b5ar_02_m12Col b5ar_02_m22Col
      b5ar_02_hsI b5ar_02_hσI b5ar_02_heI
      6 48 1
      2221 256 (b5ar_02_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_119 <|
  hr
private theorem b5ar_02_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_02_m11 b5ar_02_m12 b5ar_02_m22
      b5ar_02_m11Col b5ar_02_m12Col b5ar_02_m22Col
      b5ar_02_hsI b5ar_02_hσI b5ar_02_heI
      6 48 1
      3221 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_02_m11 b5ar_02_m12 b5ar_02_m22
      b5ar_02_m11Col b5ar_02_m12Col b5ar_02_m22Col
      b5ar_02_hsI b5ar_02_hσI b5ar_02_heI
      6 48 1
      2557 256 (b5ar_02_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_179 <|
  hr
private theorem b5ar_02_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_02_m11 b5ar_02_m12 b5ar_02_m22
      b5ar_02_m11Col b5ar_02_m12Col b5ar_02_m22Col
      b5ar_02_hsI b5ar_02_hσI b5ar_02_heI
      6 48 1
      5445 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_02_m11 b5ar_02_m12 b5ar_02_m22
      b5ar_02_m11Col b5ar_02_m12Col b5ar_02_m22Col
      b5ar_02_hsI b5ar_02_hσI b5ar_02_heI
      6 48 1
      3221 256 (b5ar_02_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_239 <|
  hr
private theorem b5ar_02_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_02_m11 b5ar_02_m12 b5ar_02_m22
      b5ar_02_m11Col b5ar_02_m12Col b5ar_02_m22Col
      b5ar_02_hsI b5ar_02_hσI b5ar_02_heI
      6 48 1
      5445 256 b5ar_02_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5ar_02_ev6_279 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5ar_02_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_02_m11 b5ar_02_m12 b5ar_02_m22
      b5ar_02_m11Col b5ar_02_m12Col b5ar_02_m22Col
      b5ar_02_hsI b5ar_02_hσI b5ar_02_heI
      6 48 1
      7 1 b5ar_02_ev6_boxes = true :=
  b5ar_02_ev6_ok_s0 <|
  b5ar_02_ev6_ok_s1 <|
  b5ar_02_ev6_ok_s2 <|
  b5ar_02_ev6_ok_s3 <|
  b5ar_02_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
