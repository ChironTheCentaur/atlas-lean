/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA04abCore

/-!
# Mixed Even Chunk 3 for `[0.51425,0.515]x[1.36125,1.363125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7bbha_04ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbha_04ab_ev6_0 :
    m7bbha_04ab_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_1 :
    m7bbha_04ab_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_2 :
    m7bbha_04ab_evBoxOk 6 ⟨1795, 1799, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_3 :
    m7bbha_04ab_evBoxOk 6 ⟨1799, 1803, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_4 :
    m7bbha_04ab_evBoxOk 6 ⟨1803, 1811, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_5 :
    m7bbha_04ab_evBoxOk 6 ⟨1811, 1819, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_6 :
    m7bbha_04ab_evBoxOk 6 ⟨1819, 1827, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_7 :
    m7bbha_04ab_evBoxOk 6 ⟨1827, 1835, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_8 :
    m7bbha_04ab_evBoxOk 6 ⟨1835, 1843, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_9 :
    m7bbha_04ab_evBoxOk 6 ⟨1843, 1851, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_10 :
    m7bbha_04ab_evBoxOk 6 ⟨1851, 1859, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_11 :
    m7bbha_04ab_evBoxOk 6 ⟨1859, 1867, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_12 :
    m7bbha_04ab_evBoxOk 6 ⟨1867, 1883, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_13 :
    m7bbha_04ab_evBoxOk 6 ⟨1883, 1899, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_14 :
    m7bbha_04ab_evBoxOk 6 ⟨1899, 1915, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_15 :
    m7bbha_04ab_evBoxOk 6 ⟨1915, 1931, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_16 :
    m7bbha_04ab_evBoxOk 6 ⟨1931, 1947, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_17 :
    m7bbha_04ab_evBoxOk 6 ⟨1947, 1963, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_18 :
    m7bbha_04ab_evBoxOk 6 ⟨1963, 1979, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_19 :
    m7bbha_04ab_evBoxOk 6 ⟨1979, 1995, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_20 :
    m7bbha_04ab_evBoxOk 6 ⟨1995, 2011, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_21 :
    m7bbha_04ab_evBoxOk 6 ⟨2011, 2027, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_22 :
    m7bbha_04ab_evBoxOk 6 ⟨2027, 2035, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_23 :
    m7bbha_04ab_evBoxOk 6 ⟨2035, 2043, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_24 :
    m7bbha_04ab_evBoxOk 6 ⟨2043, 2051, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_25 :
    m7bbha_04ab_evBoxOk 6 ⟨2051, 2059, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_26 :
    m7bbha_04ab_evBoxOk 6 ⟨2059, 2067, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_27 :
    m7bbha_04ab_evBoxOk 6 ⟨2067, 2075, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_28 :
    m7bbha_04ab_evBoxOk 6 ⟨2075, 2083, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_29 :
    m7bbha_04ab_evBoxOk 6 ⟨2083, 2091, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_30 :
    m7bbha_04ab_evBoxOk 6 ⟨2091, 2099, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_31 :
    m7bbha_04ab_evBoxOk 6 ⟨2099, 2107, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_32 :
    m7bbha_04ab_evBoxOk 6 ⟨2107, 2115, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_33 :
    m7bbha_04ab_evBoxOk 6 ⟨2115, 2123, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_34 :
    m7bbha_04ab_evBoxOk 6 ⟨2123, 2131, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_35 :
    m7bbha_04ab_evBoxOk 6 ⟨2131, 2139, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_36 :
    m7bbha_04ab_evBoxOk 6 ⟨2139, 2147, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_37 :
    m7bbha_04ab_evBoxOk 6 ⟨2147, 2163, 256, 20, 8, 2⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_38 :
    m7bbha_04ab_evBoxOk 6 ⟨2163, 2179, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_39 :
    m7bbha_04ab_evBoxOk 6 ⟨2179, 2195, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_40 :
    m7bbha_04ab_evBoxOk 6 ⟨2195, 2203, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_41 :
    m7bbha_04ab_evBoxOk 6 ⟨2203, 2211, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_42 :
    m7bbha_04ab_evBoxOk 6 ⟨2211, 2219, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_43 :
    m7bbha_04ab_evBoxOk 6 ⟨2219, 2227, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_44 :
    m7bbha_04ab_evBoxOk 6 ⟨2227, 2235, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_45 :
    m7bbha_04ab_evBoxOk 6 ⟨2235, 2243, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_46 :
    m7bbha_04ab_evBoxOk 6 ⟨2243, 2251, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_47 :
    m7bbha_04ab_evBoxOk 6 ⟨2251, 2259, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_48 :
    m7bbha_04ab_evBoxOk 6 ⟨2259, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_49 :
    m7bbha_04ab_evBoxOk 6 ⟨2267, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_50 :
    m7bbha_04ab_evBoxOk 6 ⟨2275, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_51 :
    m7bbha_04ab_evBoxOk 6 ⟨2283, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_52 :
    m7bbha_04ab_evBoxOk 6 ⟨2291, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_53 :
    m7bbha_04ab_evBoxOk 6 ⟨2299, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_54 :
    m7bbha_04ab_evBoxOk 6 ⟨2307, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_55 :
    m7bbha_04ab_evBoxOk 6 ⟨2315, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_56 :
    m7bbha_04ab_evBoxOk 6 ⟨2323, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_57 :
    m7bbha_04ab_evBoxOk 6 ⟨2331, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_58 :
    m7bbha_04ab_evBoxOk 6 ⟨2339, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_59 :
    m7bbha_04ab_evBoxOk 6 ⟨2347, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_60 :
    m7bbha_04ab_evBoxOk 6 ⟨2355, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_61 :
    m7bbha_04ab_evBoxOk 6 ⟨2363, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_62 :
    m7bbha_04ab_evBoxOk 6 ⟨2371, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_63 :
    m7bbha_04ab_evBoxOk 6 ⟨2379, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_64 :
    m7bbha_04ab_evBoxOk 6 ⟨2387, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_65 :
    m7bbha_04ab_evBoxOk 6 ⟨2395, 2403, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_66 :
    m7bbha_04ab_evBoxOk 6 ⟨2403, 2411, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_67 :
    m7bbha_04ab_evBoxOk 6 ⟨2411, 2419, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_68 :
    m7bbha_04ab_evBoxOk 6 ⟨2419, 2427, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_69 :
    m7bbha_04ab_evBoxOk 6 ⟨2427, 2431, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_70 :
    m7bbha_04ab_evBoxOk 6 ⟨2431, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_71 :
    m7bbha_04ab_evBoxOk 6 ⟨2435, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_72 :
    m7bbha_04ab_evBoxOk 6 ⟨2439, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_73 :
    m7bbha_04ab_evBoxOk 6 ⟨2443, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_74 :
    m7bbha_04ab_evBoxOk 6 ⟨2447, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_75 :
    m7bbha_04ab_evBoxOk 6 ⟨2451, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_76 :
    m7bbha_04ab_evBoxOk 6 ⟨2455, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_77 :
    m7bbha_04ab_evBoxOk 6 ⟨2459, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_78 :
    m7bbha_04ab_evBoxOk 6 ⟨2463, 2467, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_79 :
    m7bbha_04ab_evBoxOk 6 ⟨2467, 2471, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_80 :
    m7bbha_04ab_evBoxOk 6 ⟨2471, 2475, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_81 :
    m7bbha_04ab_evBoxOk 6 ⟨2475, 2479, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_82 :
    m7bbha_04ab_evBoxOk 6 ⟨2479, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_83 :
    m7bbha_04ab_evBoxOk 6 ⟨2483, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_84 :
    m7bbha_04ab_evBoxOk 6 ⟨2487, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_85 :
    m7bbha_04ab_evBoxOk 6 ⟨2491, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_86 :
    m7bbha_04ab_evBoxOk 6 ⟨2495, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_87 :
    m7bbha_04ab_evBoxOk 6 ⟨2499, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_88 :
    m7bbha_04ab_evBoxOk 6 ⟨2503, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_89 :
    m7bbha_04ab_evBoxOk 6 ⟨2507, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_90 :
    m7bbha_04ab_evBoxOk 6 ⟨2511, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_91 :
    m7bbha_04ab_evBoxOk 6 ⟨2515, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_92 :
    m7bbha_04ab_evBoxOk 6 ⟨2519, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_93 :
    m7bbha_04ab_evBoxOk 6 ⟨2523, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_94 :
    m7bbha_04ab_evBoxOk 6 ⟨2527, 2531, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_95 :
    m7bbha_04ab_evBoxOk 6 ⟨2531, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_96 :
    m7bbha_04ab_evBoxOk 6 ⟨2535, 2539, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_97 :
    m7bbha_04ab_evBoxOk 6 ⟨2539, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_98 :
    m7bbha_04ab_evBoxOk 6 ⟨2543, 2547, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_99 :
    m7bbha_04ab_evBoxOk 6 ⟨2547, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_100 :
    m7bbha_04ab_evBoxOk 6 ⟨2551, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_101 :
    m7bbha_04ab_evBoxOk 6 ⟨2555, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_102 :
    m7bbha_04ab_evBoxOk 6 ⟨2559, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_103 :
    m7bbha_04ab_evBoxOk 6 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_104 :
    m7bbha_04ab_evBoxOk 6 ⟨2567, 2575, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_105 :
    m7bbha_04ab_evBoxOk 6 ⟨2575, 2583, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_106 :
    m7bbha_04ab_evBoxOk 6 ⟨2583, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_107 :
    m7bbha_04ab_evBoxOk 6 ⟨2591, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_108 :
    m7bbha_04ab_evBoxOk 6 ⟨2599, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_109 :
    m7bbha_04ab_evBoxOk 6 ⟨2607, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_110 :
    m7bbha_04ab_evBoxOk 6 ⟨2615, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_111 :
    m7bbha_04ab_evBoxOk 6 ⟨2623, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_112 :
    m7bbha_04ab_evBoxOk 6 ⟨2631, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_113 :
    m7bbha_04ab_evBoxOk 6 ⟨2639, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_114 :
    m7bbha_04ab_evBoxOk 6 ⟨2647, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_115 :
    m7bbha_04ab_evBoxOk 6 ⟨2655, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_116 :
    m7bbha_04ab_evBoxOk 6 ⟨2663, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_117 :
    m7bbha_04ab_evBoxOk 6 ⟨2671, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_118 :
    m7bbha_04ab_evBoxOk 6 ⟨2679, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_119 :
    m7bbha_04ab_evBoxOk 6 ⟨2687, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_120 :
    m7bbha_04ab_evBoxOk 6 ⟨2695, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_121 :
    m7bbha_04ab_evBoxOk 6 ⟨2703, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_122 :
    m7bbha_04ab_evBoxOk 6 ⟨2711, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_123 :
    m7bbha_04ab_evBoxOk 6 ⟨2719, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_124 :
    m7bbha_04ab_evBoxOk 6 ⟨2727, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_125 :
    m7bbha_04ab_evBoxOk 6 ⟨2735, 2743, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_126 :
    m7bbha_04ab_evBoxOk 6 ⟨2743, 2751, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_127 :
    m7bbha_04ab_evBoxOk 6 ⟨2751, 2759, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_128 :
    m7bbha_04ab_evBoxOk 6 ⟨2759, 2775, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_129 :
    m7bbha_04ab_evBoxOk 6 ⟨2775, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_130 :
    m7bbha_04ab_evBoxOk 6 ⟨2791, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_131 :
    m7bbha_04ab_evBoxOk 6 ⟨2807, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_132 :
    m7bbha_04ab_evBoxOk 6 ⟨2823, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_133 :
    m7bbha_04ab_evBoxOk 6 ⟨2839, 2855, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_134 :
    m7bbha_04ab_evBoxOk 6 ⟨2855, 2871, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_135 :
    m7bbha_04ab_evBoxOk 6 ⟨2871, 2887, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_136 :
    m7bbha_04ab_evBoxOk 6 ⟨2887, 2903, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_137 :
    m7bbha_04ab_evBoxOk 6 ⟨2903, 2919, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_138 :
    m7bbha_04ab_evBoxOk 6 ⟨2919, 2935, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_139 :
    m7bbha_04ab_evBoxOk 6 ⟨2935, 2951, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_140 :
    m7bbha_04ab_evBoxOk 6 ⟨2951, 2967, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_141 :
    m7bbha_04ab_evBoxOk 6 ⟨2967, 2983, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_142 :
    m7bbha_04ab_evBoxOk 6 ⟨2983, 2999, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_143 :
    m7bbha_04ab_evBoxOk 6 ⟨2999, 3015, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_144 :
    m7bbha_04ab_evBoxOk 6 ⟨3015, 3031, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_145 :
    m7bbha_04ab_evBoxOk 6 ⟨3031, 3047, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_146 :
    m7bbha_04ab_evBoxOk 6 ⟨3047, 3063, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_147 :
    m7bbha_04ab_evBoxOk 6 ⟨3063, 3079, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_148 :
    m7bbha_04ab_evBoxOk 6 ⟨3079, 3095, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_149 :
    m7bbha_04ab_evBoxOk 6 ⟨3095, 3111, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_150 :
    m7bbha_04ab_evBoxOk 6 ⟨3111, 3127, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_151 :
    m7bbha_04ab_evBoxOk 6 ⟨3127, 3143, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_152 :
    m7bbha_04ab_evBoxOk 6 ⟨3143, 3159, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_153 :
    m7bbha_04ab_evBoxOk 6 ⟨3159, 3175, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_154 :
    m7bbha_04ab_evBoxOk 6 ⟨3175, 3191, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_155 :
    m7bbha_04ab_evBoxOk 6 ⟨3191, 3207, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_156 :
    m7bbha_04ab_evBoxOk 6 ⟨3207, 3223, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_157 :
    m7bbha_04ab_evBoxOk 6 ⟨3223, 3239, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_158 :
    m7bbha_04ab_evBoxOk 6 ⟨3239, 3255, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_159 :
    m7bbha_04ab_evBoxOk 6 ⟨3255, 3271, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_160 :
    m7bbha_04ab_evBoxOk 6 ⟨3271, 3303, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_161 :
    m7bbha_04ab_evBoxOk 6 ⟨3303, 3335, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_162 :
    m7bbha_04ab_evBoxOk 6 ⟨3335, 3367, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_163 :
    m7bbha_04ab_evBoxOk 6 ⟨3367, 3399, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_164 :
    m7bbha_04ab_evBoxOk 6 ⟨3399, 3431, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_165 :
    m7bbha_04ab_evBoxOk 6 ⟨3431, 3463, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_166 :
    m7bbha_04ab_evBoxOk 6 ⟨3463, 3495, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_167 :
    m7bbha_04ab_evBoxOk 6 ⟨3495, 3527, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_168 :
    m7bbha_04ab_evBoxOk 6 ⟨3527, 3559, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_169 :
    m7bbha_04ab_evBoxOk 6 ⟨3559, 3591, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_170 :
    m7bbha_04ab_evBoxOk 6 ⟨3591, 3623, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_171 :
    m7bbha_04ab_evBoxOk 6 ⟨3623, 3655, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_172 :
    m7bbha_04ab_evBoxOk 6 ⟨3655, 3687, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_173 :
    m7bbha_04ab_evBoxOk 6 ⟨3687, 3719, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_174 :
    m7bbha_04ab_evBoxOk 6 ⟨3719, 3751, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_175 :
    m7bbha_04ab_evBoxOk 6 ⟨3751, 3783, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_176 :
    m7bbha_04ab_evBoxOk 6 ⟨3783, 3815, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_177 :
    m7bbha_04ab_evBoxOk 6 ⟨3815, 3847, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_178 :
    m7bbha_04ab_evBoxOk 6 ⟨3847, 3879, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_179 :
    m7bbha_04ab_evBoxOk 6 ⟨3879, 3911, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_180 :
    m7bbha_04ab_evBoxOk 6 ⟨3911, 3943, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_181 :
    m7bbha_04ab_evBoxOk 6 ⟨3943, 3975, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_182 :
    m7bbha_04ab_evBoxOk 6 ⟨3975, 4039, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_183 :
    m7bbha_04ab_evBoxOk 6 ⟨4039, 4103, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_184 :
    m7bbha_04ab_evBoxOk 6 ⟨4103, 4167, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_185 :
    m7bbha_04ab_evBoxOk 6 ⟨4167, 4231, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_186 :
    m7bbha_04ab_evBoxOk 6 ⟨4231, 4295, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_187 :
    m7bbha_04ab_evBoxOk 6 ⟨4295, 4359, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_188 :
    m7bbha_04ab_evBoxOk 6 ⟨4359, 4423, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_189 :
    m7bbha_04ab_evBoxOk 6 ⟨4423, 4487, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_190 :
    m7bbha_04ab_evBoxOk 6 ⟨4487, 4551, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_191 :
    m7bbha_04ab_evBoxOk 6 ⟨4551, 4615, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_192 :
    m7bbha_04ab_evBoxOk 6 ⟨4615, 4679, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_193 :
    m7bbha_04ab_evBoxOk 6 ⟨4679, 4743, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_194 :
    m7bbha_04ab_evBoxOk 6 ⟨4743, 4807, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_195 :
    m7bbha_04ab_evBoxOk 6 ⟨4807, 4871, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_196 :
    m7bbha_04ab_evBoxOk 6 ⟨4871, 4935, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_197 :
    m7bbha_04ab_evBoxOk 6 ⟨4935, 4999, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_198 :
    m7bbha_04ab_evBoxOk 6 ⟨4999, 5063, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_199 :
    m7bbha_04ab_evBoxOk 6 ⟨5063, 5191, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_200 :
    m7bbha_04ab_evBoxOk 6 ⟨5191, 5319, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_201 :
    m7bbha_04ab_evBoxOk 6 ⟨5319, 5447, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_202 :
    m7bbha_04ab_evBoxOk 6 ⟨5447, 5575, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_203 :
    m7bbha_04ab_evBoxOk 6 ⟨5575, 5703, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_204 :
    m7bbha_04ab_evBoxOk 6 ⟨5703, 5831, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_205 :
    m7bbha_04ab_evBoxOk 6 ⟨5831, 5959, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_206 :
    m7bbha_04ab_evBoxOk 6 ⟨5959, 6087, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_207 :
    m7bbha_04ab_evBoxOk 6 ⟨6087, 6215, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_208 :
    m7bbha_04ab_evBoxOk 6 ⟨6215, 6343, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_209 :
    m7bbha_04ab_evBoxOk 6 ⟨6343, 6471, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_210 :
    m7bbha_04ab_evBoxOk 6 ⟨6471, 6599, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_211 :
    m7bbha_04ab_evBoxOk 6 ⟨6599, 6727, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_212 :
    m7bbha_04ab_evBoxOk 6 ⟨6727, 6855, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_213 :
    m7bbha_04ab_evBoxOk 6 ⟨6855, 6983, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_214 :
    m7bbha_04ab_evBoxOk 6 ⟨6983, 7111, 256, 11, 5, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_215 :
    m7bbha_04ab_evBoxOk 6 ⟨7111, 7239, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_216 :
    m7bbha_04ab_evBoxOk 6 ⟨7239, 7367, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_217 :
    m7bbha_04ab_evBoxOk 6 ⟨7367, 7623, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_218 :
    m7bbha_04ab_evBoxOk 6 ⟨7623, 7879, 256, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_219 :
    m7bbha_04ab_evBoxOk 6 ⟨7879, 8135, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_220 :
    m7bbha_04ab_evBoxOk 6 ⟨8135, 8391, 256, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_221 :
    m7bbha_04ab_evBoxOk 6 ⟨8391, 8647, 256, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_222 :
    m7bbha_04ab_evBoxOk 6 ⟨8647, 8903, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_223 :
    m7bbha_04ab_evBoxOk 6 ⟨8903, 9159, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_224 :
    m7bbha_04ab_evBoxOk 6 ⟨9159, 9415, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_225 :
    m7bbha_04ab_evBoxOk 6 ⟨9415, 9671, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_226 :
    m7bbha_04ab_evBoxOk 6 ⟨9671, 9927, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_227 :
    m7bbha_04ab_evBoxOk 6 ⟨9927, 10183, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_228 :
    m7bbha_04ab_evBoxOk 6 ⟨10183, 10439, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_229 :
    m7bbha_04ab_evBoxOk 6 ⟨10439, 10695, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_230 :
    m7bbha_04ab_evBoxOk 6 ⟨10695, 10951, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_231 :
    m7bbha_04ab_evBoxOk 6 ⟨10951, 11207, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_232 :
    m7bbha_04ab_evBoxOk 6 ⟨11207, 11463, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_233 :
    m7bbha_04ab_evBoxOk 6 ⟨11463, 11719, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_234 :
    m7bbha_04ab_evBoxOk 6 ⟨11719, 11975, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_235 :
    m7bbha_04ab_evBoxOk 6 ⟨11975, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbha_04ab_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_m11 m7bbha_04ab_m12 m7bbha_04ab_m22
      m7bbha_04ab_m11Col m7bbha_04ab_m12Col m7bbha_04ab_m22Col
      m7bbha_04ab_hsI m7bbha_04ab_hσI m7bbha_04ab_heI
      6 48 1
      2355 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_m11 m7bbha_04ab_m12 m7bbha_04ab_m22
      m7bbha_04ab_m11Col m7bbha_04ab_m12Col m7bbha_04ab_m22Col
      m7bbha_04ab_hsI m7bbha_04ab_hσI m7bbha_04ab_heI
      6 48 1
      7 1 (m7bbha_04ab_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_59 <|
  hr
private theorem m7bbha_04ab_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_m11 m7bbha_04ab_m12 m7bbha_04ab_m22
      m7bbha_04ab_m11Col m7bbha_04ab_m12Col m7bbha_04ab_m22Col
      m7bbha_04ab_hsI m7bbha_04ab_hσI m7bbha_04ab_heI
      6 48 1
      2695 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_m11 m7bbha_04ab_m12 m7bbha_04ab_m22
      m7bbha_04ab_m11Col m7bbha_04ab_m12Col m7bbha_04ab_m22Col
      m7bbha_04ab_hsI m7bbha_04ab_hσI m7bbha_04ab_heI
      6 48 1
      2355 256 (m7bbha_04ab_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_119 <|
  hr
private theorem m7bbha_04ab_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_m11 m7bbha_04ab_m12 m7bbha_04ab_m22
      m7bbha_04ab_m11Col m7bbha_04ab_m12Col m7bbha_04ab_m22Col
      m7bbha_04ab_hsI m7bbha_04ab_hσI m7bbha_04ab_heI
      6 48 1
      3911 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_m11 m7bbha_04ab_m12 m7bbha_04ab_m22
      m7bbha_04ab_m11Col m7bbha_04ab_m12Col m7bbha_04ab_m22Col
      m7bbha_04ab_hsI m7bbha_04ab_hσI m7bbha_04ab_heI
      6 48 1
      2695 256 (m7bbha_04ab_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_179 <|
  hr
private theorem m7bbha_04ab_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_m11 m7bbha_04ab_m12 m7bbha_04ab_m22
      m7bbha_04ab_m11Col m7bbha_04ab_m12Col m7bbha_04ab_m22Col
      m7bbha_04ab_hsI m7bbha_04ab_hσI m7bbha_04ab_heI
      6 48 1
      3911 256 m7bbha_04ab_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ab_ev6_235 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bbha_04ab_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ab_m11 m7bbha_04ab_m12 m7bbha_04ab_m22
      m7bbha_04ab_m11Col m7bbha_04ab_m12Col m7bbha_04ab_m22Col
      m7bbha_04ab_hsI m7bbha_04ab_hσI m7bbha_04ab_heI
      6 48 1
      7 1 m7bbha_04ab_ev6_boxes = true :=
  m7bbha_04ab_ev6_ok_s0 <|
  m7bbha_04ab_ev6_ok_s1 <|
  m7bbha_04ab_ev6_ok_s2 <|
  m7bbha_04ab_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
