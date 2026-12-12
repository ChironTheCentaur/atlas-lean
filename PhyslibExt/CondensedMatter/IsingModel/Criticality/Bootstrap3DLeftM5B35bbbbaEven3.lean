/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaCore

/-!
# Mixed Even Chunk 3 for `[0.511625,0.512]x[1.32875,1.329375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m5b_35bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbbba_ev6_0 :
    m5b_35bbbba_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_1 :
    m5b_35bbbba_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_2 :
    m5b_35bbbba_evBoxOk 6 ⟨1795, 1799, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_3 :
    m5b_35bbbba_evBoxOk 6 ⟨1799, 1803, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_4 :
    m5b_35bbbba_evBoxOk 6 ⟨1803, 1811, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_5 :
    m5b_35bbbba_evBoxOk 6 ⟨1811, 1819, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_6 :
    m5b_35bbbba_evBoxOk 6 ⟨1819, 1827, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_7 :
    m5b_35bbbba_evBoxOk 6 ⟨1827, 1835, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_8 :
    m5b_35bbbba_evBoxOk 6 ⟨1835, 1843, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_9 :
    m5b_35bbbba_evBoxOk 6 ⟨1843, 1859, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_10 :
    m5b_35bbbba_evBoxOk 6 ⟨1859, 1875, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_11 :
    m5b_35bbbba_evBoxOk 6 ⟨1875, 1891, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_12 :
    m5b_35bbbba_evBoxOk 6 ⟨1891, 1907, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_13 :
    m5b_35bbbba_evBoxOk 6 ⟨1907, 1923, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_14 :
    m5b_35bbbba_evBoxOk 6 ⟨1923, 1939, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_15 :
    m5b_35bbbba_evBoxOk 6 ⟨1939, 1955, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_16 :
    m5b_35bbbba_evBoxOk 6 ⟨1955, 1971, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_17 :
    m5b_35bbbba_evBoxOk 6 ⟨1971, 1987, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_18 :
    m5b_35bbbba_evBoxOk 6 ⟨1987, 2003, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_19 :
    m5b_35bbbba_evBoxOk 6 ⟨2003, 2019, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_20 :
    m5b_35bbbba_evBoxOk 6 ⟨2019, 2035, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_21 :
    m5b_35bbbba_evBoxOk 6 ⟨2035, 2051, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_22 :
    m5b_35bbbba_evBoxOk 6 ⟨2051, 2067, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_23 :
    m5b_35bbbba_evBoxOk 6 ⟨2067, 2083, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_24 :
    m5b_35bbbba_evBoxOk 6 ⟨2083, 2099, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_25 :
    m5b_35bbbba_evBoxOk 6 ⟨2099, 2115, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_26 :
    m5b_35bbbba_evBoxOk 6 ⟨2115, 2131, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_27 :
    m5b_35bbbba_evBoxOk 6 ⟨2131, 2147, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_28 :
    m5b_35bbbba_evBoxOk 6 ⟨2147, 2163, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_29 :
    m5b_35bbbba_evBoxOk 6 ⟨2163, 2179, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_30 :
    m5b_35bbbba_evBoxOk 6 ⟨2179, 2195, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_31 :
    m5b_35bbbba_evBoxOk 6 ⟨2195, 2211, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_32 :
    m5b_35bbbba_evBoxOk 6 ⟨2211, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_33 :
    m5b_35bbbba_evBoxOk 6 ⟨2227, 2243, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_34 :
    m5b_35bbbba_evBoxOk 6 ⟨2243, 2259, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_35 :
    m5b_35bbbba_evBoxOk 6 ⟨2259, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_36 :
    m5b_35bbbba_evBoxOk 6 ⟨2267, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_37 :
    m5b_35bbbba_evBoxOk 6 ⟨2275, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_38 :
    m5b_35bbbba_evBoxOk 6 ⟨2283, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_39 :
    m5b_35bbbba_evBoxOk 6 ⟨2291, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_40 :
    m5b_35bbbba_evBoxOk 6 ⟨2299, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_41 :
    m5b_35bbbba_evBoxOk 6 ⟨2307, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_42 :
    m5b_35bbbba_evBoxOk 6 ⟨2315, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_43 :
    m5b_35bbbba_evBoxOk 6 ⟨2323, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_44 :
    m5b_35bbbba_evBoxOk 6 ⟨2331, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_45 :
    m5b_35bbbba_evBoxOk 6 ⟨2339, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_46 :
    m5b_35bbbba_evBoxOk 6 ⟨2347, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_47 :
    m5b_35bbbba_evBoxOk 6 ⟨2355, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_48 :
    m5b_35bbbba_evBoxOk 6 ⟨2363, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_49 :
    m5b_35bbbba_evBoxOk 6 ⟨2371, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_50 :
    m5b_35bbbba_evBoxOk 6 ⟨2379, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_51 :
    m5b_35bbbba_evBoxOk 6 ⟨2387, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_52 :
    m5b_35bbbba_evBoxOk 6 ⟨2395, 2403, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_53 :
    m5b_35bbbba_evBoxOk 6 ⟨2403, 2411, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_54 :
    m5b_35bbbba_evBoxOk 6 ⟨2411, 2419, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_55 :
    m5b_35bbbba_evBoxOk 6 ⟨2419, 2427, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_56 :
    m5b_35bbbba_evBoxOk 6 ⟨2427, 2435, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_57 :
    m5b_35bbbba_evBoxOk 6 ⟨2435, 2443, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_58 :
    m5b_35bbbba_evBoxOk 6 ⟨2443, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_59 :
    m5b_35bbbba_evBoxOk 6 ⟨2447, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_60 :
    m5b_35bbbba_evBoxOk 6 ⟨2451, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_61 :
    m5b_35bbbba_evBoxOk 6 ⟨2455, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_62 :
    m5b_35bbbba_evBoxOk 6 ⟨2459, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_63 :
    m5b_35bbbba_evBoxOk 6 ⟨2463, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_64 :
    m5b_35bbbba_evBoxOk 6 ⟨2467, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_65 :
    m5b_35bbbba_evBoxOk 6 ⟨2471, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_66 :
    m5b_35bbbba_evBoxOk 6 ⟨2475, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_67 :
    m5b_35bbbba_evBoxOk 6 ⟨2479, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_68 :
    m5b_35bbbba_evBoxOk 6 ⟨2483, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_69 :
    m5b_35bbbba_evBoxOk 6 ⟨2487, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_70 :
    m5b_35bbbba_evBoxOk 6 ⟨2491, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_71 :
    m5b_35bbbba_evBoxOk 6 ⟨2495, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_72 :
    m5b_35bbbba_evBoxOk 6 ⟨2499, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_73 :
    m5b_35bbbba_evBoxOk 6 ⟨2503, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_74 :
    m5b_35bbbba_evBoxOk 6 ⟨2507, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_75 :
    m5b_35bbbba_evBoxOk 6 ⟨2511, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_76 :
    m5b_35bbbba_evBoxOk 6 ⟨2515, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_77 :
    m5b_35bbbba_evBoxOk 6 ⟨2519, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_78 :
    m5b_35bbbba_evBoxOk 6 ⟨2523, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_79 :
    m5b_35bbbba_evBoxOk 6 ⟨2527, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_80 :
    m5b_35bbbba_evBoxOk 6 ⟨2531, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_81 :
    m5b_35bbbba_evBoxOk 6 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_82 :
    m5b_35bbbba_evBoxOk 6 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_83 :
    m5b_35bbbba_evBoxOk 6 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_84 :
    m5b_35bbbba_evBoxOk 6 ⟨2547, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_85 :
    m5b_35bbbba_evBoxOk 6 ⟨2551, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_86 :
    m5b_35bbbba_evBoxOk 6 ⟨2555, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_87 :
    m5b_35bbbba_evBoxOk 6 ⟨2559, 2563, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_88 :
    m5b_35bbbba_evBoxOk 6 ⟨2563, 2567, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_89 :
    m5b_35bbbba_evBoxOk 6 ⟨2567, 2571, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_90 :
    m5b_35bbbba_evBoxOk 6 ⟨2571, 2575, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_91 :
    m5b_35bbbba_evBoxOk 6 ⟨2575, 2579, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_92 :
    m5b_35bbbba_evBoxOk 6 ⟨2579, 2583, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_93 :
    m5b_35bbbba_evBoxOk 6 ⟨2583, 2587, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_94 :
    m5b_35bbbba_evBoxOk 6 ⟨2587, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_95 :
    m5b_35bbbba_evBoxOk 6 ⟨2591, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_96 :
    m5b_35bbbba_evBoxOk 6 ⟨2595, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_97 :
    m5b_35bbbba_evBoxOk 6 ⟨2599, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_98 :
    m5b_35bbbba_evBoxOk 6 ⟨2603, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_99 :
    m5b_35bbbba_evBoxOk 6 ⟨2607, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_100 :
    m5b_35bbbba_evBoxOk 6 ⟨2611, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_101 :
    m5b_35bbbba_evBoxOk 6 ⟨2615, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_102 :
    m5b_35bbbba_evBoxOk 6 ⟨2619, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_103 :
    m5b_35bbbba_evBoxOk 6 ⟨2623, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_104 :
    m5b_35bbbba_evBoxOk 6 ⟨2627, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_105 :
    m5b_35bbbba_evBoxOk 6 ⟨2631, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_106 :
    m5b_35bbbba_evBoxOk 6 ⟨2635, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_107 :
    m5b_35bbbba_evBoxOk 6 ⟨2639, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_108 :
    m5b_35bbbba_evBoxOk 6 ⟨2643, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_109 :
    m5b_35bbbba_evBoxOk 6 ⟨2647, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_110 :
    m5b_35bbbba_evBoxOk 6 ⟨2651, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_111 :
    m5b_35bbbba_evBoxOk 6 ⟨2655, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_112 :
    m5b_35bbbba_evBoxOk 6 ⟨2659, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_113 :
    m5b_35bbbba_evBoxOk 6 ⟨2663, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_114 :
    m5b_35bbbba_evBoxOk 6 ⟨2667, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_115 :
    m5b_35bbbba_evBoxOk 6 ⟨2671, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_116 :
    m5b_35bbbba_evBoxOk 6 ⟨2675, 2683, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_117 :
    m5b_35bbbba_evBoxOk 6 ⟨2683, 2691, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_118 :
    m5b_35bbbba_evBoxOk 6 ⟨2691, 2699, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_119 :
    m5b_35bbbba_evBoxOk 6 ⟨2699, 2707, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_120 :
    m5b_35bbbba_evBoxOk 6 ⟨2707, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_121 :
    m5b_35bbbba_evBoxOk 6 ⟨2715, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_122 :
    m5b_35bbbba_evBoxOk 6 ⟨2723, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_123 :
    m5b_35bbbba_evBoxOk 6 ⟨2731, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_124 :
    m5b_35bbbba_evBoxOk 6 ⟨2739, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_125 :
    m5b_35bbbba_evBoxOk 6 ⟨2747, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_126 :
    m5b_35bbbba_evBoxOk 6 ⟨2755, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_127 :
    m5b_35bbbba_evBoxOk 6 ⟨2763, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_128 :
    m5b_35bbbba_evBoxOk 6 ⟨2771, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_129 :
    m5b_35bbbba_evBoxOk 6 ⟨2779, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_130 :
    m5b_35bbbba_evBoxOk 6 ⟨2787, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_131 :
    m5b_35bbbba_evBoxOk 6 ⟨2795, 2803, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_132 :
    m5b_35bbbba_evBoxOk 6 ⟨2803, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_133 :
    m5b_35bbbba_evBoxOk 6 ⟨2811, 2819, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_134 :
    m5b_35bbbba_evBoxOk 6 ⟨2819, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_135 :
    m5b_35bbbba_evBoxOk 6 ⟨2827, 2835, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_136 :
    m5b_35bbbba_evBoxOk 6 ⟨2835, 2843, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_137 :
    m5b_35bbbba_evBoxOk 6 ⟨2843, 2851, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_138 :
    m5b_35bbbba_evBoxOk 6 ⟨2851, 2859, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_139 :
    m5b_35bbbba_evBoxOk 6 ⟨2859, 2867, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_140 :
    m5b_35bbbba_evBoxOk 6 ⟨2867, 2875, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_141 :
    m5b_35bbbba_evBoxOk 6 ⟨2875, 2883, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_142 :
    m5b_35bbbba_evBoxOk 6 ⟨2883, 2891, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_143 :
    m5b_35bbbba_evBoxOk 6 ⟨2891, 2899, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_144 :
    m5b_35bbbba_evBoxOk 6 ⟨2899, 2915, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_145 :
    m5b_35bbbba_evBoxOk 6 ⟨2915, 2931, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_146 :
    m5b_35bbbba_evBoxOk 6 ⟨2931, 2947, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_147 :
    m5b_35bbbba_evBoxOk 6 ⟨2947, 2963, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_148 :
    m5b_35bbbba_evBoxOk 6 ⟨2963, 2979, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_149 :
    m5b_35bbbba_evBoxOk 6 ⟨2979, 2995, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_150 :
    m5b_35bbbba_evBoxOk 6 ⟨2995, 3011, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_151 :
    m5b_35bbbba_evBoxOk 6 ⟨3011, 3027, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_152 :
    m5b_35bbbba_evBoxOk 6 ⟨3027, 3043, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_153 :
    m5b_35bbbba_evBoxOk 6 ⟨3043, 3059, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_154 :
    m5b_35bbbba_evBoxOk 6 ⟨3059, 3075, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_155 :
    m5b_35bbbba_evBoxOk 6 ⟨3075, 3091, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_156 :
    m5b_35bbbba_evBoxOk 6 ⟨3091, 3107, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_157 :
    m5b_35bbbba_evBoxOk 6 ⟨3107, 3123, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_158 :
    m5b_35bbbba_evBoxOk 6 ⟨3123, 3139, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_159 :
    m5b_35bbbba_evBoxOk 6 ⟨3139, 3155, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_160 :
    m5b_35bbbba_evBoxOk 6 ⟨3155, 3171, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_161 :
    m5b_35bbbba_evBoxOk 6 ⟨3171, 3187, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_162 :
    m5b_35bbbba_evBoxOk 6 ⟨3187, 3203, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_163 :
    m5b_35bbbba_evBoxOk 6 ⟨3203, 3219, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_164 :
    m5b_35bbbba_evBoxOk 6 ⟨3219, 3235, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_165 :
    m5b_35bbbba_evBoxOk 6 ⟨3235, 3251, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_166 :
    m5b_35bbbba_evBoxOk 6 ⟨3251, 3283, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_167 :
    m5b_35bbbba_evBoxOk 6 ⟨3283, 3315, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_168 :
    m5b_35bbbba_evBoxOk 6 ⟨3315, 3347, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_169 :
    m5b_35bbbba_evBoxOk 6 ⟨3347, 3379, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_170 :
    m5b_35bbbba_evBoxOk 6 ⟨3379, 3411, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_171 :
    m5b_35bbbba_evBoxOk 6 ⟨3411, 3443, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_172 :
    m5b_35bbbba_evBoxOk 6 ⟨3443, 3475, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_173 :
    m5b_35bbbba_evBoxOk 6 ⟨3475, 3507, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_174 :
    m5b_35bbbba_evBoxOk 6 ⟨3507, 3539, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_175 :
    m5b_35bbbba_evBoxOk 6 ⟨3539, 3571, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_176 :
    m5b_35bbbba_evBoxOk 6 ⟨3571, 3603, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_177 :
    m5b_35bbbba_evBoxOk 6 ⟨3603, 3635, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_178 :
    m5b_35bbbba_evBoxOk 6 ⟨3635, 3667, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_179 :
    m5b_35bbbba_evBoxOk 6 ⟨3667, 3699, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_180 :
    m5b_35bbbba_evBoxOk 6 ⟨3699, 3731, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_181 :
    m5b_35bbbba_evBoxOk 6 ⟨3731, 3763, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_182 :
    m5b_35bbbba_evBoxOk 6 ⟨3763, 3795, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_183 :
    m5b_35bbbba_evBoxOk 6 ⟨3795, 3827, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_184 :
    m5b_35bbbba_evBoxOk 6 ⟨3827, 3891, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_185 :
    m5b_35bbbba_evBoxOk 6 ⟨3891, 3955, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_186 :
    m5b_35bbbba_evBoxOk 6 ⟨3955, 4019, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_187 :
    m5b_35bbbba_evBoxOk 6 ⟨4019, 4083, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_188 :
    m5b_35bbbba_evBoxOk 6 ⟨4083, 4147, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_189 :
    m5b_35bbbba_evBoxOk 6 ⟨4147, 4211, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_190 :
    m5b_35bbbba_evBoxOk 6 ⟨4211, 4275, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_191 :
    m5b_35bbbba_evBoxOk 6 ⟨4275, 4339, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_192 :
    m5b_35bbbba_evBoxOk 6 ⟨4339, 4403, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_193 :
    m5b_35bbbba_evBoxOk 6 ⟨4403, 4467, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_194 :
    m5b_35bbbba_evBoxOk 6 ⟨4467, 4531, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_195 :
    m5b_35bbbba_evBoxOk 6 ⟨4531, 4595, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_196 :
    m5b_35bbbba_evBoxOk 6 ⟨4595, 4659, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_197 :
    m5b_35bbbba_evBoxOk 6 ⟨4659, 4723, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_198 :
    m5b_35bbbba_evBoxOk 6 ⟨4723, 4787, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_199 :
    m5b_35bbbba_evBoxOk 6 ⟨4787, 4851, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_200 :
    m5b_35bbbba_evBoxOk 6 ⟨4851, 4915, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_201 :
    m5b_35bbbba_evBoxOk 6 ⟨4915, 5043, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_202 :
    m5b_35bbbba_evBoxOk 6 ⟨5043, 5171, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_203 :
    m5b_35bbbba_evBoxOk 6 ⟨5171, 5299, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_204 :
    m5b_35bbbba_evBoxOk 6 ⟨5299, 5427, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_205 :
    m5b_35bbbba_evBoxOk 6 ⟨5427, 5555, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_206 :
    m5b_35bbbba_evBoxOk 6 ⟨5555, 5683, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_207 :
    m5b_35bbbba_evBoxOk 6 ⟨5683, 5811, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_208 :
    m5b_35bbbba_evBoxOk 6 ⟨5811, 5939, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_209 :
    m5b_35bbbba_evBoxOk 6 ⟨5939, 6067, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_210 :
    m5b_35bbbba_evBoxOk 6 ⟨6067, 6195, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_211 :
    m5b_35bbbba_evBoxOk 6 ⟨6195, 6323, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_212 :
    m5b_35bbbba_evBoxOk 6 ⟨6323, 6451, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_213 :
    m5b_35bbbba_evBoxOk 6 ⟨6451, 6579, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_214 :
    m5b_35bbbba_evBoxOk 6 ⟨6579, 6707, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_215 :
    m5b_35bbbba_evBoxOk 6 ⟨6707, 6835, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_216 :
    m5b_35bbbba_evBoxOk 6 ⟨6835, 6963, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_217 :
    m5b_35bbbba_evBoxOk 6 ⟨6963, 7091, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_218 :
    m5b_35bbbba_evBoxOk 6 ⟨7091, 7219, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_219 :
    m5b_35bbbba_evBoxOk 6 ⟨7219, 7475, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_220 :
    m5b_35bbbba_evBoxOk 6 ⟨7475, 7731, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_221 :
    m5b_35bbbba_evBoxOk 6 ⟨7731, 7987, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_222 :
    m5b_35bbbba_evBoxOk 6 ⟨7987, 8243, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_223 :
    m5b_35bbbba_evBoxOk 6 ⟨8243, 8499, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_224 :
    m5b_35bbbba_evBoxOk 6 ⟨8499, 8755, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_225 :
    m5b_35bbbba_evBoxOk 6 ⟨8755, 9011, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_226 :
    m5b_35bbbba_evBoxOk 6 ⟨9011, 9267, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_227 :
    m5b_35bbbba_evBoxOk 6 ⟨9267, 9523, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_228 :
    m5b_35bbbba_evBoxOk 6 ⟨9523, 9779, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_229 :
    m5b_35bbbba_evBoxOk 6 ⟨9779, 10035, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_230 :
    m5b_35bbbba_evBoxOk 6 ⟨10035, 10291, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_231 :
    m5b_35bbbba_evBoxOk 6 ⟨10291, 10547, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_232 :
    m5b_35bbbba_evBoxOk 6 ⟨10547, 10803, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_233 :
    m5b_35bbbba_evBoxOk 6 ⟨10803, 11059, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_234 :
    m5b_35bbbba_evBoxOk 6 ⟨11059, 11315, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_235 :
    m5b_35bbbba_evBoxOk 6 ⟨11315, 11571, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_236 :
    m5b_35bbbba_evBoxOk 6 ⟨11571, 11827, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_237 :
    m5b_35bbbba_evBoxOk 6 ⟨11827, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_m11 m5b_35bbbba_m12 m5b_35bbbba_m22
      m5b_35bbbba_m11Col m5b_35bbbba_m12Col m5b_35bbbba_m22Col
      m5b_35bbbba_hsI m5b_35bbbba_hσI m5b_35bbbba_heI
      6 48 1
      2451 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_m11 m5b_35bbbba_m12 m5b_35bbbba_m22
      m5b_35bbbba_m11Col m5b_35bbbba_m12Col m5b_35bbbba_m22Col
      m5b_35bbbba_hsI m5b_35bbbba_hσI m5b_35bbbba_heI
      6 48 1
      7 1 (m5b_35bbbba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_59 <|
  hr
private theorem m5b_35bbbba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_m11 m5b_35bbbba_m12 m5b_35bbbba_m22
      m5b_35bbbba_m11Col m5b_35bbbba_m12Col m5b_35bbbba_m22Col
      m5b_35bbbba_hsI m5b_35bbbba_hσI m5b_35bbbba_heI
      6 48 1
      2707 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_m11 m5b_35bbbba_m12 m5b_35bbbba_m22
      m5b_35bbbba_m11Col m5b_35bbbba_m12Col m5b_35bbbba_m22Col
      m5b_35bbbba_hsI m5b_35bbbba_hσI m5b_35bbbba_heI
      6 48 1
      2451 256 (m5b_35bbbba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_119 <|
  hr
private theorem m5b_35bbbba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_m11 m5b_35bbbba_m12 m5b_35bbbba_m22
      m5b_35bbbba_m11Col m5b_35bbbba_m12Col m5b_35bbbba_m22Col
      m5b_35bbbba_hsI m5b_35bbbba_hσI m5b_35bbbba_heI
      6 48 1
      3699 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_m11 m5b_35bbbba_m12 m5b_35bbbba_m22
      m5b_35bbbba_m11Col m5b_35bbbba_m12Col m5b_35bbbba_m22Col
      m5b_35bbbba_hsI m5b_35bbbba_hσI m5b_35bbbba_heI
      6 48 1
      2707 256 (m5b_35bbbba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_179 <|
  hr
private theorem m5b_35bbbba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_m11 m5b_35bbbba_m12 m5b_35bbbba_m22
      m5b_35bbbba_m11Col m5b_35bbbba_m12Col m5b_35bbbba_m22Col
      m5b_35bbbba_hsI m5b_35bbbba_hσI m5b_35bbbba_heI
      6 48 1
      3699 256 m5b_35bbbba_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_ev6_237 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5b_35bbbba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_m11 m5b_35bbbba_m12 m5b_35bbbba_m22
      m5b_35bbbba_m11Col m5b_35bbbba_m12Col m5b_35bbbba_m22Col
      m5b_35bbbba_hsI m5b_35bbbba_hσI m5b_35bbbba_heI
      6 48 1
      7 1 m5b_35bbbba_ev6_boxes = true :=
  m5b_35bbbba_ev6_ok_s0 <|
  m5b_35bbbba_ev6_ok_s1 <|
  m5b_35bbbba_ev6_ok_s2 <|
  m5b_35bbbba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
