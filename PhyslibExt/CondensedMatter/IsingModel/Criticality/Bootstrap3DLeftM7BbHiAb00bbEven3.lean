/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00bbCore

/-!
# Mixed Even Chunk 3 for `[0.51275,0.5135]x[1.366875,1.36875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7bbhab_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhab_00bb_ev6_0 :
    m7bbhab_00bb_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_1 :
    m7bbhab_00bb_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_2 :
    m7bbhab_00bb_evBoxOk 6 ⟨1795, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_3 :
    m7bbhab_00bb_evBoxOk 6 ⟨1799, 1803, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_4 :
    m7bbhab_00bb_evBoxOk 6 ⟨1803, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_5 :
    m7bbhab_00bb_evBoxOk 6 ⟨1811, 1819, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_6 :
    m7bbhab_00bb_evBoxOk 6 ⟨1819, 1827, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_7 :
    m7bbhab_00bb_evBoxOk 6 ⟨1827, 1835, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_8 :
    m7bbhab_00bb_evBoxOk 6 ⟨1835, 1843, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_9 :
    m7bbhab_00bb_evBoxOk 6 ⟨1843, 1851, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_10 :
    m7bbhab_00bb_evBoxOk 6 ⟨1851, 1859, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_11 :
    m7bbhab_00bb_evBoxOk 6 ⟨1859, 1867, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_12 :
    m7bbhab_00bb_evBoxOk 6 ⟨1867, 1875, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_13 :
    m7bbhab_00bb_evBoxOk 6 ⟨1875, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_14 :
    m7bbhab_00bb_evBoxOk 6 ⟨1891, 1907, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_15 :
    m7bbhab_00bb_evBoxOk 6 ⟨1907, 1923, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_16 :
    m7bbhab_00bb_evBoxOk 6 ⟨1923, 1939, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_17 :
    m7bbhab_00bb_evBoxOk 6 ⟨1939, 1955, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_18 :
    m7bbhab_00bb_evBoxOk 6 ⟨1955, 1971, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_19 :
    m7bbhab_00bb_evBoxOk 6 ⟨1971, 1987, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_20 :
    m7bbhab_00bb_evBoxOk 6 ⟨1987, 2003, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_21 :
    m7bbhab_00bb_evBoxOk 6 ⟨2003, 2019, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_22 :
    m7bbhab_00bb_evBoxOk 6 ⟨2019, 2035, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_23 :
    m7bbhab_00bb_evBoxOk 6 ⟨2035, 2051, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_24 :
    m7bbhab_00bb_evBoxOk 6 ⟨2051, 2067, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_25 :
    m7bbhab_00bb_evBoxOk 6 ⟨2067, 2083, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_26 :
    m7bbhab_00bb_evBoxOk 6 ⟨2083, 2099, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_27 :
    m7bbhab_00bb_evBoxOk 6 ⟨2099, 2115, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_28 :
    m7bbhab_00bb_evBoxOk 6 ⟨2115, 2131, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_29 :
    m7bbhab_00bb_evBoxOk 6 ⟨2131, 2147, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_30 :
    m7bbhab_00bb_evBoxOk 6 ⟨2147, 2163, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_31 :
    m7bbhab_00bb_evBoxOk 6 ⟨2163, 2179, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_32 :
    m7bbhab_00bb_evBoxOk 6 ⟨2179, 2195, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_33 :
    m7bbhab_00bb_evBoxOk 6 ⟨2195, 2211, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_34 :
    m7bbhab_00bb_evBoxOk 6 ⟨2211, 2227, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_35 :
    m7bbhab_00bb_evBoxOk 6 ⟨2227, 2243, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_36 :
    m7bbhab_00bb_evBoxOk 6 ⟨2243, 2251, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_37 :
    m7bbhab_00bb_evBoxOk 6 ⟨2251, 2259, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_38 :
    m7bbhab_00bb_evBoxOk 6 ⟨2259, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_39 :
    m7bbhab_00bb_evBoxOk 6 ⟨2267, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_40 :
    m7bbhab_00bb_evBoxOk 6 ⟨2275, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_41 :
    m7bbhab_00bb_evBoxOk 6 ⟨2283, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_42 :
    m7bbhab_00bb_evBoxOk 6 ⟨2291, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_43 :
    m7bbhab_00bb_evBoxOk 6 ⟨2299, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_44 :
    m7bbhab_00bb_evBoxOk 6 ⟨2307, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_45 :
    m7bbhab_00bb_evBoxOk 6 ⟨2315, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_46 :
    m7bbhab_00bb_evBoxOk 6 ⟨2323, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_47 :
    m7bbhab_00bb_evBoxOk 6 ⟨2331, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_48 :
    m7bbhab_00bb_evBoxOk 6 ⟨2339, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_49 :
    m7bbhab_00bb_evBoxOk 6 ⟨2347, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_50 :
    m7bbhab_00bb_evBoxOk 6 ⟨2355, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_51 :
    m7bbhab_00bb_evBoxOk 6 ⟨2363, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_52 :
    m7bbhab_00bb_evBoxOk 6 ⟨2371, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_53 :
    m7bbhab_00bb_evBoxOk 6 ⟨2379, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_54 :
    m7bbhab_00bb_evBoxOk 6 ⟨2387, 2395, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_55 :
    m7bbhab_00bb_evBoxOk 6 ⟨2395, 2403, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_56 :
    m7bbhab_00bb_evBoxOk 6 ⟨2403, 2411, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_57 :
    m7bbhab_00bb_evBoxOk 6 ⟨2411, 2419, 256, 20, 8, 2⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_58 :
    m7bbhab_00bb_evBoxOk 6 ⟨2419, 2423, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_59 :
    m7bbhab_00bb_evBoxOk 6 ⟨2423, 2427, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_60 :
    m7bbhab_00bb_evBoxOk 6 ⟨2427, 2431, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_61 :
    m7bbhab_00bb_evBoxOk 6 ⟨2431, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_62 :
    m7bbhab_00bb_evBoxOk 6 ⟨2435, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_63 :
    m7bbhab_00bb_evBoxOk 6 ⟨2439, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_64 :
    m7bbhab_00bb_evBoxOk 6 ⟨2443, 2447, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_65 :
    m7bbhab_00bb_evBoxOk 6 ⟨2447, 2451, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_66 :
    m7bbhab_00bb_evBoxOk 6 ⟨2451, 2455, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_67 :
    m7bbhab_00bb_evBoxOk 6 ⟨2455, 2459, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_68 :
    m7bbhab_00bb_evBoxOk 6 ⟨2459, 2463, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_69 :
    m7bbhab_00bb_evBoxOk 6 ⟨2463, 2467, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_70 :
    m7bbhab_00bb_evBoxOk 6 ⟨2467, 2471, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_71 :
    m7bbhab_00bb_evBoxOk 6 ⟨2471, 2475, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_72 :
    m7bbhab_00bb_evBoxOk 6 ⟨2475, 2479, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_73 :
    m7bbhab_00bb_evBoxOk 6 ⟨2479, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_74 :
    m7bbhab_00bb_evBoxOk 6 ⟨2483, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_75 :
    m7bbhab_00bb_evBoxOk 6 ⟨2487, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_76 :
    m7bbhab_00bb_evBoxOk 6 ⟨2491, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_77 :
    m7bbhab_00bb_evBoxOk 6 ⟨2495, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_78 :
    m7bbhab_00bb_evBoxOk 6 ⟨2499, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_79 :
    m7bbhab_00bb_evBoxOk 6 ⟨2503, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_80 :
    m7bbhab_00bb_evBoxOk 6 ⟨2507, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_81 :
    m7bbhab_00bb_evBoxOk 6 ⟨2511, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_82 :
    m7bbhab_00bb_evBoxOk 6 ⟨2515, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_83 :
    m7bbhab_00bb_evBoxOk 6 ⟨2519, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_84 :
    m7bbhab_00bb_evBoxOk 6 ⟨2523, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_85 :
    m7bbhab_00bb_evBoxOk 6 ⟨2527, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_86 :
    m7bbhab_00bb_evBoxOk 6 ⟨2531, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_87 :
    m7bbhab_00bb_evBoxOk 6 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_88 :
    m7bbhab_00bb_evBoxOk 6 ⟨2539, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_89 :
    m7bbhab_00bb_evBoxOk 6 ⟨2543, 2547, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_90 :
    m7bbhab_00bb_evBoxOk 6 ⟨2547, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_91 :
    m7bbhab_00bb_evBoxOk 6 ⟨2551, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_92 :
    m7bbhab_00bb_evBoxOk 6 ⟨2555, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_93 :
    m7bbhab_00bb_evBoxOk 6 ⟨2559, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_94 :
    m7bbhab_00bb_evBoxOk 6 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_95 :
    m7bbhab_00bb_evBoxOk 6 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_96 :
    m7bbhab_00bb_evBoxOk 6 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_97 :
    m7bbhab_00bb_evBoxOk 6 ⟨2575, 2583, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_98 :
    m7bbhab_00bb_evBoxOk 6 ⟨2583, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_99 :
    m7bbhab_00bb_evBoxOk 6 ⟨2591, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_100 :
    m7bbhab_00bb_evBoxOk 6 ⟨2599, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_101 :
    m7bbhab_00bb_evBoxOk 6 ⟨2607, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_102 :
    m7bbhab_00bb_evBoxOk 6 ⟨2615, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_103 :
    m7bbhab_00bb_evBoxOk 6 ⟨2623, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_104 :
    m7bbhab_00bb_evBoxOk 6 ⟨2631, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_105 :
    m7bbhab_00bb_evBoxOk 6 ⟨2639, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_106 :
    m7bbhab_00bb_evBoxOk 6 ⟨2647, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_107 :
    m7bbhab_00bb_evBoxOk 6 ⟨2655, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_108 :
    m7bbhab_00bb_evBoxOk 6 ⟨2663, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_109 :
    m7bbhab_00bb_evBoxOk 6 ⟨2671, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_110 :
    m7bbhab_00bb_evBoxOk 6 ⟨2679, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_111 :
    m7bbhab_00bb_evBoxOk 6 ⟨2687, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_112 :
    m7bbhab_00bb_evBoxOk 6 ⟨2695, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_113 :
    m7bbhab_00bb_evBoxOk 6 ⟨2703, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_114 :
    m7bbhab_00bb_evBoxOk 6 ⟨2711, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_115 :
    m7bbhab_00bb_evBoxOk 6 ⟨2719, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_116 :
    m7bbhab_00bb_evBoxOk 6 ⟨2727, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_117 :
    m7bbhab_00bb_evBoxOk 6 ⟨2735, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_118 :
    m7bbhab_00bb_evBoxOk 6 ⟨2743, 2751, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_119 :
    m7bbhab_00bb_evBoxOk 6 ⟨2751, 2759, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_120 :
    m7bbhab_00bb_evBoxOk 6 ⟨2759, 2767, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_121 :
    m7bbhab_00bb_evBoxOk 6 ⟨2767, 2783, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_122 :
    m7bbhab_00bb_evBoxOk 6 ⟨2783, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_123 :
    m7bbhab_00bb_evBoxOk 6 ⟨2799, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_124 :
    m7bbhab_00bb_evBoxOk 6 ⟨2815, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_125 :
    m7bbhab_00bb_evBoxOk 6 ⟨2831, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_126 :
    m7bbhab_00bb_evBoxOk 6 ⟨2847, 2863, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_127 :
    m7bbhab_00bb_evBoxOk 6 ⟨2863, 2879, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_128 :
    m7bbhab_00bb_evBoxOk 6 ⟨2879, 2895, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_129 :
    m7bbhab_00bb_evBoxOk 6 ⟨2895, 2911, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_130 :
    m7bbhab_00bb_evBoxOk 6 ⟨2911, 2927, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_131 :
    m7bbhab_00bb_evBoxOk 6 ⟨2927, 2943, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_132 :
    m7bbhab_00bb_evBoxOk 6 ⟨2943, 2959, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_133 :
    m7bbhab_00bb_evBoxOk 6 ⟨2959, 2975, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_134 :
    m7bbhab_00bb_evBoxOk 6 ⟨2975, 2991, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_135 :
    m7bbhab_00bb_evBoxOk 6 ⟨2991, 3007, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_136 :
    m7bbhab_00bb_evBoxOk 6 ⟨3007, 3023, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_137 :
    m7bbhab_00bb_evBoxOk 6 ⟨3023, 3039, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_138 :
    m7bbhab_00bb_evBoxOk 6 ⟨3039, 3055, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_139 :
    m7bbhab_00bb_evBoxOk 6 ⟨3055, 3071, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_140 :
    m7bbhab_00bb_evBoxOk 6 ⟨3071, 3087, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_141 :
    m7bbhab_00bb_evBoxOk 6 ⟨3087, 3103, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_142 :
    m7bbhab_00bb_evBoxOk 6 ⟨3103, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_143 :
    m7bbhab_00bb_evBoxOk 6 ⟨3119, 3135, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_144 :
    m7bbhab_00bb_evBoxOk 6 ⟨3135, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_145 :
    m7bbhab_00bb_evBoxOk 6 ⟨3151, 3167, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_146 :
    m7bbhab_00bb_evBoxOk 6 ⟨3167, 3183, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_147 :
    m7bbhab_00bb_evBoxOk 6 ⟨3183, 3199, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_148 :
    m7bbhab_00bb_evBoxOk 6 ⟨3199, 3215, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_149 :
    m7bbhab_00bb_evBoxOk 6 ⟨3215, 3231, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_150 :
    m7bbhab_00bb_evBoxOk 6 ⟨3231, 3247, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_151 :
    m7bbhab_00bb_evBoxOk 6 ⟨3247, 3279, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_152 :
    m7bbhab_00bb_evBoxOk 6 ⟨3279, 3311, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_153 :
    m7bbhab_00bb_evBoxOk 6 ⟨3311, 3343, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_154 :
    m7bbhab_00bb_evBoxOk 6 ⟨3343, 3375, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_155 :
    m7bbhab_00bb_evBoxOk 6 ⟨3375, 3407, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_156 :
    m7bbhab_00bb_evBoxOk 6 ⟨3407, 3439, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_157 :
    m7bbhab_00bb_evBoxOk 6 ⟨3439, 3471, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_158 :
    m7bbhab_00bb_evBoxOk 6 ⟨3471, 3503, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_159 :
    m7bbhab_00bb_evBoxOk 6 ⟨3503, 3535, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_160 :
    m7bbhab_00bb_evBoxOk 6 ⟨3535, 3567, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_161 :
    m7bbhab_00bb_evBoxOk 6 ⟨3567, 3599, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_162 :
    m7bbhab_00bb_evBoxOk 6 ⟨3599, 3631, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_163 :
    m7bbhab_00bb_evBoxOk 6 ⟨3631, 3663, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_164 :
    m7bbhab_00bb_evBoxOk 6 ⟨3663, 3695, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_165 :
    m7bbhab_00bb_evBoxOk 6 ⟨3695, 3727, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_166 :
    m7bbhab_00bb_evBoxOk 6 ⟨3727, 3759, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_167 :
    m7bbhab_00bb_evBoxOk 6 ⟨3759, 3791, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_168 :
    m7bbhab_00bb_evBoxOk 6 ⟨3791, 3823, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_169 :
    m7bbhab_00bb_evBoxOk 6 ⟨3823, 3855, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_170 :
    m7bbhab_00bb_evBoxOk 6 ⟨3855, 3887, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_171 :
    m7bbhab_00bb_evBoxOk 6 ⟨3887, 3919, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_172 :
    m7bbhab_00bb_evBoxOk 6 ⟨3919, 3983, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_173 :
    m7bbhab_00bb_evBoxOk 6 ⟨3983, 4047, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_174 :
    m7bbhab_00bb_evBoxOk 6 ⟨4047, 4111, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_175 :
    m7bbhab_00bb_evBoxOk 6 ⟨4111, 4175, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_176 :
    m7bbhab_00bb_evBoxOk 6 ⟨4175, 4239, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_177 :
    m7bbhab_00bb_evBoxOk 6 ⟨4239, 4303, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_178 :
    m7bbhab_00bb_evBoxOk 6 ⟨4303, 4367, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_179 :
    m7bbhab_00bb_evBoxOk 6 ⟨4367, 4431, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_180 :
    m7bbhab_00bb_evBoxOk 6 ⟨4431, 4495, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_181 :
    m7bbhab_00bb_evBoxOk 6 ⟨4495, 4559, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_182 :
    m7bbhab_00bb_evBoxOk 6 ⟨4559, 4623, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_183 :
    m7bbhab_00bb_evBoxOk 6 ⟨4623, 4687, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_184 :
    m7bbhab_00bb_evBoxOk 6 ⟨4687, 4751, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_185 :
    m7bbhab_00bb_evBoxOk 6 ⟨4751, 4815, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_186 :
    m7bbhab_00bb_evBoxOk 6 ⟨4815, 4879, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_187 :
    m7bbhab_00bb_evBoxOk 6 ⟨4879, 4943, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_188 :
    m7bbhab_00bb_evBoxOk 6 ⟨4943, 5071, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_189 :
    m7bbhab_00bb_evBoxOk 6 ⟨5071, 5199, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_190 :
    m7bbhab_00bb_evBoxOk 6 ⟨5199, 5327, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_191 :
    m7bbhab_00bb_evBoxOk 6 ⟨5327, 5455, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_192 :
    m7bbhab_00bb_evBoxOk 6 ⟨5455, 5583, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_193 :
    m7bbhab_00bb_evBoxOk 6 ⟨5583, 5711, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_194 :
    m7bbhab_00bb_evBoxOk 6 ⟨5711, 5839, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_195 :
    m7bbhab_00bb_evBoxOk 6 ⟨5839, 5967, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_196 :
    m7bbhab_00bb_evBoxOk 6 ⟨5967, 6095, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_197 :
    m7bbhab_00bb_evBoxOk 6 ⟨6095, 6223, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_198 :
    m7bbhab_00bb_evBoxOk 6 ⟨6223, 6351, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_199 :
    m7bbhab_00bb_evBoxOk 6 ⟨6351, 6479, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_200 :
    m7bbhab_00bb_evBoxOk 6 ⟨6479, 6607, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_201 :
    m7bbhab_00bb_evBoxOk 6 ⟨6607, 6735, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_202 :
    m7bbhab_00bb_evBoxOk 6 ⟨6735, 6863, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_203 :
    m7bbhab_00bb_evBoxOk 6 ⟨6863, 6991, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_204 :
    m7bbhab_00bb_evBoxOk 6 ⟨6991, 7119, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_205 :
    m7bbhab_00bb_evBoxOk 6 ⟨7119, 7375, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_206 :
    m7bbhab_00bb_evBoxOk 6 ⟨7375, 7631, 256, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_207 :
    m7bbhab_00bb_evBoxOk 6 ⟨7631, 7887, 256, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_208 :
    m7bbhab_00bb_evBoxOk 6 ⟨7887, 8143, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_209 :
    m7bbhab_00bb_evBoxOk 6 ⟨8143, 8399, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_210 :
    m7bbhab_00bb_evBoxOk 6 ⟨8399, 8655, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_211 :
    m7bbhab_00bb_evBoxOk 6 ⟨8655, 8911, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_212 :
    m7bbhab_00bb_evBoxOk 6 ⟨8911, 9167, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_213 :
    m7bbhab_00bb_evBoxOk 6 ⟨9167, 9423, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_214 :
    m7bbhab_00bb_evBoxOk 6 ⟨9423, 9679, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_215 :
    m7bbhab_00bb_evBoxOk 6 ⟨9679, 9935, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_216 :
    m7bbhab_00bb_evBoxOk 6 ⟨9935, 10191, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_217 :
    m7bbhab_00bb_evBoxOk 6 ⟨10191, 10447, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_218 :
    m7bbhab_00bb_evBoxOk 6 ⟨10447, 10703, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_219 :
    m7bbhab_00bb_evBoxOk 6 ⟨10703, 10959, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_220 :
    m7bbhab_00bb_evBoxOk 6 ⟨10959, 11215, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_221 :
    m7bbhab_00bb_evBoxOk 6 ⟨11215, 11471, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_222 :
    m7bbhab_00bb_evBoxOk 6 ⟨11471, 11983, 256, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_223 :
    m7bbhab_00bb_evBoxOk 6 ⟨11983, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_m11 m7bbhab_00bb_m12 m7bbhab_00bb_m22
      m7bbhab_00bb_m11Col m7bbhab_00bb_m12Col m7bbhab_00bb_m22Col
      m7bbhab_00bb_hsI m7bbhab_00bb_hσI m7bbhab_00bb_heI
      6 48 1
      2427 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_m11 m7bbhab_00bb_m12 m7bbhab_00bb_m22
      m7bbhab_00bb_m11Col m7bbhab_00bb_m12Col m7bbhab_00bb_m22Col
      m7bbhab_00bb_hsI m7bbhab_00bb_hσI m7bbhab_00bb_heI
      6 48 1
      7 1 (m7bbhab_00bb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_59 <|
  hr
private theorem m7bbhab_00bb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_m11 m7bbhab_00bb_m12 m7bbhab_00bb_m22
      m7bbhab_00bb_m11Col m7bbhab_00bb_m12Col m7bbhab_00bb_m22Col
      m7bbhab_00bb_hsI m7bbhab_00bb_hσI m7bbhab_00bb_heI
      6 48 1
      2759 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_m11 m7bbhab_00bb_m12 m7bbhab_00bb_m22
      m7bbhab_00bb_m11Col m7bbhab_00bb_m12Col m7bbhab_00bb_m22Col
      m7bbhab_00bb_hsI m7bbhab_00bb_hσI m7bbhab_00bb_heI
      6 48 1
      2427 256 (m7bbhab_00bb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_119 <|
  hr
private theorem m7bbhab_00bb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_m11 m7bbhab_00bb_m12 m7bbhab_00bb_m22
      m7bbhab_00bb_m11Col m7bbhab_00bb_m12Col m7bbhab_00bb_m22Col
      m7bbhab_00bb_hsI m7bbhab_00bb_hσI m7bbhab_00bb_heI
      6 48 1
      4431 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_m11 m7bbhab_00bb_m12 m7bbhab_00bb_m22
      m7bbhab_00bb_m11Col m7bbhab_00bb_m12Col m7bbhab_00bb_m22Col
      m7bbhab_00bb_hsI m7bbhab_00bb_hσI m7bbhab_00bb_heI
      6 48 1
      2759 256 (m7bbhab_00bb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_179 <|
  hr
private theorem m7bbhab_00bb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_m11 m7bbhab_00bb_m12 m7bbhab_00bb_m22
      m7bbhab_00bb_m11Col m7bbhab_00bb_m12Col m7bbhab_00bb_m22Col
      m7bbhab_00bb_hsI m7bbhab_00bb_hσI m7bbhab_00bb_heI
      6 48 1
      4431 256 m7bbhab_00bb_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_ev6_223 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bbhab_00bb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_m11 m7bbhab_00bb_m12 m7bbhab_00bb_m22
      m7bbhab_00bb_m11Col m7bbhab_00bb_m12Col m7bbhab_00bb_m22Col
      m7bbhab_00bb_hsI m7bbhab_00bb_hσI m7bbhab_00bb_heI
      6 48 1
      7 1 m7bbhab_00bb_ev6_boxes = true :=
  m7bbhab_00bb_ev6_ok_s0 <|
  m7bbhab_00bb_ev6_ok_s1 <|
  m7bbhab_00bb_ev6_ok_s2 <|
  m7bbhab_00bb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
