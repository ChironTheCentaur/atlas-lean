/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A31bbbCore

/-!
# Mixed Even Chunk 3 for `[0.5165,0.517]x[1.27875,1.28]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m8a_31bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_31bbb_ev6_0 :
    m8a_31bbb_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_1 :
    m8a_31bbb_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_2 :
    m8a_31bbb_evBoxOk 6 ⟨1795, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_3 :
    m8a_31bbb_evBoxOk 6 ⟨1799, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_4 :
    m8a_31bbb_evBoxOk 6 ⟨1803, 1807, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_5 :
    m8a_31bbb_evBoxOk 6 ⟨1807, 1811, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_6 :
    m8a_31bbb_evBoxOk 6 ⟨1811, 1815, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_7 :
    m8a_31bbb_evBoxOk 6 ⟨1815, 1819, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_8 :
    m8a_31bbb_evBoxOk 6 ⟨1819, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_9 :
    m8a_31bbb_evBoxOk 6 ⟨1827, 1835, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_10 :
    m8a_31bbb_evBoxOk 6 ⟨1835, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_11 :
    m8a_31bbb_evBoxOk 6 ⟨1843, 1851, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_12 :
    m8a_31bbb_evBoxOk 6 ⟨1851, 1859, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_13 :
    m8a_31bbb_evBoxOk 6 ⟨1859, 1867, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_14 :
    m8a_31bbb_evBoxOk 6 ⟨1867, 1875, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_15 :
    m8a_31bbb_evBoxOk 6 ⟨1875, 1883, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_16 :
    m8a_31bbb_evBoxOk 6 ⟨1883, 1891, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_17 :
    m8a_31bbb_evBoxOk 6 ⟨1891, 1899, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_18 :
    m8a_31bbb_evBoxOk 6 ⟨1899, 1907, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_19 :
    m8a_31bbb_evBoxOk 6 ⟨1907, 1915, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_20 :
    m8a_31bbb_evBoxOk 6 ⟨1915, 1923, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_21 :
    m8a_31bbb_evBoxOk 6 ⟨1923, 1931, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_22 :
    m8a_31bbb_evBoxOk 6 ⟨1931, 1939, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_23 :
    m8a_31bbb_evBoxOk 6 ⟨1939, 1947, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_24 :
    m8a_31bbb_evBoxOk 6 ⟨1947, 1955, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_25 :
    m8a_31bbb_evBoxOk 6 ⟨1955, 1963, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_26 :
    m8a_31bbb_evBoxOk 6 ⟨1963, 1971, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_27 :
    m8a_31bbb_evBoxOk 6 ⟨1971, 1979, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_28 :
    m8a_31bbb_evBoxOk 6 ⟨1979, 1987, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_29 :
    m8a_31bbb_evBoxOk 6 ⟨1987, 1995, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_30 :
    m8a_31bbb_evBoxOk 6 ⟨1995, 2003, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_31 :
    m8a_31bbb_evBoxOk 6 ⟨2003, 2011, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_32 :
    m8a_31bbb_evBoxOk 6 ⟨2011, 2019, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_33 :
    m8a_31bbb_evBoxOk 6 ⟨2019, 2027, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_34 :
    m8a_31bbb_evBoxOk 6 ⟨2027, 2035, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_35 :
    m8a_31bbb_evBoxOk 6 ⟨2035, 2043, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_36 :
    m8a_31bbb_evBoxOk 6 ⟨2043, 2051, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_37 :
    m8a_31bbb_evBoxOk 6 ⟨2051, 2059, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_38 :
    m8a_31bbb_evBoxOk 6 ⟨2059, 2067, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_39 :
    m8a_31bbb_evBoxOk 6 ⟨2067, 2075, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_40 :
    m8a_31bbb_evBoxOk 6 ⟨2075, 2083, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_41 :
    m8a_31bbb_evBoxOk 6 ⟨2083, 2091, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_42 :
    m8a_31bbb_evBoxOk 6 ⟨2091, 2099, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_43 :
    m8a_31bbb_evBoxOk 6 ⟨2099, 2107, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_44 :
    m8a_31bbb_evBoxOk 6 ⟨2107, 2115, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_45 :
    m8a_31bbb_evBoxOk 6 ⟨2115, 2123, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_46 :
    m8a_31bbb_evBoxOk 6 ⟨2123, 2131, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_47 :
    m8a_31bbb_evBoxOk 6 ⟨2131, 2139, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_48 :
    m8a_31bbb_evBoxOk 6 ⟨2139, 2147, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_49 :
    m8a_31bbb_evBoxOk 6 ⟨2147, 2155, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_50 :
    m8a_31bbb_evBoxOk 6 ⟨2155, 2163, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_51 :
    m8a_31bbb_evBoxOk 6 ⟨2163, 2171, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_52 :
    m8a_31bbb_evBoxOk 6 ⟨2171, 2179, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_53 :
    m8a_31bbb_evBoxOk 6 ⟨2179, 2187, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_54 :
    m8a_31bbb_evBoxOk 6 ⟨2187, 2195, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_55 :
    m8a_31bbb_evBoxOk 6 ⟨2195, 2203, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_56 :
    m8a_31bbb_evBoxOk 6 ⟨2203, 2211, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_57 :
    m8a_31bbb_evBoxOk 6 ⟨2211, 2219, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_58 :
    m8a_31bbb_evBoxOk 6 ⟨2219, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_59 :
    m8a_31bbb_evBoxOk 6 ⟨2227, 2235, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_60 :
    m8a_31bbb_evBoxOk 6 ⟨2235, 2243, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_61 :
    m8a_31bbb_evBoxOk 6 ⟨2243, 2251, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_62 :
    m8a_31bbb_evBoxOk 6 ⟨2251, 2259, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_63 :
    m8a_31bbb_evBoxOk 6 ⟨2259, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_64 :
    m8a_31bbb_evBoxOk 6 ⟨2267, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_65 :
    m8a_31bbb_evBoxOk 6 ⟨2275, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_66 :
    m8a_31bbb_evBoxOk 6 ⟨2283, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_67 :
    m8a_31bbb_evBoxOk 6 ⟨2291, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_68 :
    m8a_31bbb_evBoxOk 6 ⟨2299, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_69 :
    m8a_31bbb_evBoxOk 6 ⟨2307, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_70 :
    m8a_31bbb_evBoxOk 6 ⟨2315, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_71 :
    m8a_31bbb_evBoxOk 6 ⟨2323, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_72 :
    m8a_31bbb_evBoxOk 6 ⟨2331, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_73 :
    m8a_31bbb_evBoxOk 6 ⟨2339, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_74 :
    m8a_31bbb_evBoxOk 6 ⟨2347, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_75 :
    m8a_31bbb_evBoxOk 6 ⟨2355, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_76 :
    m8a_31bbb_evBoxOk 6 ⟨2363, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_77 :
    m8a_31bbb_evBoxOk 6 ⟨2371, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_78 :
    m8a_31bbb_evBoxOk 6 ⟨2379, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_79 :
    m8a_31bbb_evBoxOk 6 ⟨2387, 2395, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_80 :
    m8a_31bbb_evBoxOk 6 ⟨2395, 2403, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_81 :
    m8a_31bbb_evBoxOk 6 ⟨2403, 2411, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_82 :
    m8a_31bbb_evBoxOk 6 ⟨2411, 2419, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_83 :
    m8a_31bbb_evBoxOk 6 ⟨2419, 2427, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_84 :
    m8a_31bbb_evBoxOk 6 ⟨2427, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_85 :
    m8a_31bbb_evBoxOk 6 ⟨2435, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_86 :
    m8a_31bbb_evBoxOk 6 ⟨2443, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_87 :
    m8a_31bbb_evBoxOk 6 ⟨2451, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_88 :
    m8a_31bbb_evBoxOk 6 ⟨2459, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_89 :
    m8a_31bbb_evBoxOk 6 ⟨2467, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_90 :
    m8a_31bbb_evBoxOk 6 ⟨2475, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_91 :
    m8a_31bbb_evBoxOk 6 ⟨2483, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_92 :
    m8a_31bbb_evBoxOk 6 ⟨2491, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_93 :
    m8a_31bbb_evBoxOk 6 ⟨2499, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_94 :
    m8a_31bbb_evBoxOk 6 ⟨2507, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_95 :
    m8a_31bbb_evBoxOk 6 ⟨2515, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_96 :
    m8a_31bbb_evBoxOk 6 ⟨2523, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_97 :
    m8a_31bbb_evBoxOk 6 ⟨2531, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_98 :
    m8a_31bbb_evBoxOk 6 ⟨2539, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_99 :
    m8a_31bbb_evBoxOk 6 ⟨2547, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_100 :
    m8a_31bbb_evBoxOk 6 ⟨2555, 2563, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_101 :
    m8a_31bbb_evBoxOk 6 ⟨2563, 2571, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_102 :
    m8a_31bbb_evBoxOk 6 ⟨2571, 2579, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_103 :
    m8a_31bbb_evBoxOk 6 ⟨2579, 2587, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_104 :
    m8a_31bbb_evBoxOk 6 ⟨2587, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_105 :
    m8a_31bbb_evBoxOk 6 ⟨2595, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_106 :
    m8a_31bbb_evBoxOk 6 ⟨2603, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_107 :
    m8a_31bbb_evBoxOk 6 ⟨2611, 2619, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_108 :
    m8a_31bbb_evBoxOk 6 ⟨2619, 2627, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_109 :
    m8a_31bbb_evBoxOk 6 ⟨2627, 2635, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_110 :
    m8a_31bbb_evBoxOk 6 ⟨2635, 2643, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_111 :
    m8a_31bbb_evBoxOk 6 ⟨2643, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_112 :
    m8a_31bbb_evBoxOk 6 ⟨2651, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_113 :
    m8a_31bbb_evBoxOk 6 ⟨2659, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_114 :
    m8a_31bbb_evBoxOk 6 ⟨2667, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_115 :
    m8a_31bbb_evBoxOk 6 ⟨2675, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_116 :
    m8a_31bbb_evBoxOk 6 ⟨2683, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_117 :
    m8a_31bbb_evBoxOk 6 ⟨2691, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_118 :
    m8a_31bbb_evBoxOk 6 ⟨2699, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_119 :
    m8a_31bbb_evBoxOk 6 ⟨2707, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_120 :
    m8a_31bbb_evBoxOk 6 ⟨2715, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_121 :
    m8a_31bbb_evBoxOk 6 ⟨2723, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_122 :
    m8a_31bbb_evBoxOk 6 ⟨2731, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_123 :
    m8a_31bbb_evBoxOk 6 ⟨2739, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_124 :
    m8a_31bbb_evBoxOk 6 ⟨2747, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_125 :
    m8a_31bbb_evBoxOk 6 ⟨2755, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_126 :
    m8a_31bbb_evBoxOk 6 ⟨2763, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_127 :
    m8a_31bbb_evBoxOk 6 ⟨2771, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_128 :
    m8a_31bbb_evBoxOk 6 ⟨2779, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_129 :
    m8a_31bbb_evBoxOk 6 ⟨2787, 2795, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_130 :
    m8a_31bbb_evBoxOk 6 ⟨2795, 2803, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_131 :
    m8a_31bbb_evBoxOk 6 ⟨2803, 2811, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_132 :
    m8a_31bbb_evBoxOk 6 ⟨2811, 2827, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_133 :
    m8a_31bbb_evBoxOk 6 ⟨2827, 2843, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_134 :
    m8a_31bbb_evBoxOk 6 ⟨2843, 2859, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_135 :
    m8a_31bbb_evBoxOk 6 ⟨2859, 2875, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_136 :
    m8a_31bbb_evBoxOk 6 ⟨2875, 2891, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_137 :
    m8a_31bbb_evBoxOk 6 ⟨2891, 2907, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_138 :
    m8a_31bbb_evBoxOk 6 ⟨2907, 2923, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_139 :
    m8a_31bbb_evBoxOk 6 ⟨2923, 2939, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_140 :
    m8a_31bbb_evBoxOk 6 ⟨2939, 2955, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_141 :
    m8a_31bbb_evBoxOk 6 ⟨2955, 2971, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_142 :
    m8a_31bbb_evBoxOk 6 ⟨2971, 2987, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_143 :
    m8a_31bbb_evBoxOk 6 ⟨2987, 3003, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_144 :
    m8a_31bbb_evBoxOk 6 ⟨3003, 3019, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_145 :
    m8a_31bbb_evBoxOk 6 ⟨3019, 3035, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_146 :
    m8a_31bbb_evBoxOk 6 ⟨3035, 3051, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_147 :
    m8a_31bbb_evBoxOk 6 ⟨3051, 3067, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_148 :
    m8a_31bbb_evBoxOk 6 ⟨3067, 3083, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_149 :
    m8a_31bbb_evBoxOk 6 ⟨3083, 3099, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_150 :
    m8a_31bbb_evBoxOk 6 ⟨3099, 3115, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_151 :
    m8a_31bbb_evBoxOk 6 ⟨3115, 3147, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_152 :
    m8a_31bbb_evBoxOk 6 ⟨3147, 3179, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_153 :
    m8a_31bbb_evBoxOk 6 ⟨3179, 3211, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_154 :
    m8a_31bbb_evBoxOk 6 ⟨3211, 3243, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_155 :
    m8a_31bbb_evBoxOk 6 ⟨3243, 3275, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_156 :
    m8a_31bbb_evBoxOk 6 ⟨3275, 3307, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_157 :
    m8a_31bbb_evBoxOk 6 ⟨3307, 3339, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_158 :
    m8a_31bbb_evBoxOk 6 ⟨3339, 3371, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_159 :
    m8a_31bbb_evBoxOk 6 ⟨3371, 3403, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_160 :
    m8a_31bbb_evBoxOk 6 ⟨3403, 3435, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_161 :
    m8a_31bbb_evBoxOk 6 ⟨3435, 3467, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_162 :
    m8a_31bbb_evBoxOk 6 ⟨3467, 3499, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_163 :
    m8a_31bbb_evBoxOk 6 ⟨3499, 3531, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_164 :
    m8a_31bbb_evBoxOk 6 ⟨3531, 3563, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_165 :
    m8a_31bbb_evBoxOk 6 ⟨3563, 3595, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_166 :
    m8a_31bbb_evBoxOk 6 ⟨3595, 3627, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_167 :
    m8a_31bbb_evBoxOk 6 ⟨3627, 3659, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_168 :
    m8a_31bbb_evBoxOk 6 ⟨3659, 3723, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_169 :
    m8a_31bbb_evBoxOk 6 ⟨3723, 3787, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_170 :
    m8a_31bbb_evBoxOk 6 ⟨3787, 3851, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_171 :
    m8a_31bbb_evBoxOk 6 ⟨3851, 3915, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_172 :
    m8a_31bbb_evBoxOk 6 ⟨3915, 3979, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_173 :
    m8a_31bbb_evBoxOk 6 ⟨3979, 4043, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_174 :
    m8a_31bbb_evBoxOk 6 ⟨4043, 4107, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_175 :
    m8a_31bbb_evBoxOk 6 ⟨4107, 4171, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_176 :
    m8a_31bbb_evBoxOk 6 ⟨4171, 4235, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_177 :
    m8a_31bbb_evBoxOk 6 ⟨4235, 4299, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_178 :
    m8a_31bbb_evBoxOk 6 ⟨4299, 4363, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_179 :
    m8a_31bbb_evBoxOk 6 ⟨4363, 4427, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_180 :
    m8a_31bbb_evBoxOk 6 ⟨4427, 4491, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_181 :
    m8a_31bbb_evBoxOk 6 ⟨4491, 4555, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_182 :
    m8a_31bbb_evBoxOk 6 ⟨4555, 4619, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_183 :
    m8a_31bbb_evBoxOk 6 ⟨4619, 4683, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_184 :
    m8a_31bbb_evBoxOk 6 ⟨4683, 4747, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_185 :
    m8a_31bbb_evBoxOk 6 ⟨4747, 4875, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_186 :
    m8a_31bbb_evBoxOk 6 ⟨4875, 5003, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_187 :
    m8a_31bbb_evBoxOk 6 ⟨5003, 5131, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_188 :
    m8a_31bbb_evBoxOk 6 ⟨5131, 5259, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_189 :
    m8a_31bbb_evBoxOk 6 ⟨5259, 5387, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_190 :
    m8a_31bbb_evBoxOk 6 ⟨5387, 5515, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_191 :
    m8a_31bbb_evBoxOk 6 ⟨5515, 5643, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_192 :
    m8a_31bbb_evBoxOk 6 ⟨5643, 5771, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_193 :
    m8a_31bbb_evBoxOk 6 ⟨5771, 5899, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_194 :
    m8a_31bbb_evBoxOk 6 ⟨5899, 6027, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_195 :
    m8a_31bbb_evBoxOk 6 ⟨6027, 6155, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_196 :
    m8a_31bbb_evBoxOk 6 ⟨6155, 6283, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_197 :
    m8a_31bbb_evBoxOk 6 ⟨6283, 6411, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_198 :
    m8a_31bbb_evBoxOk 6 ⟨6411, 6539, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_199 :
    m8a_31bbb_evBoxOk 6 ⟨6539, 6667, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_200 :
    m8a_31bbb_evBoxOk 6 ⟨6667, 6795, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_201 :
    m8a_31bbb_evBoxOk 6 ⟨6795, 6923, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_202 :
    m8a_31bbb_evBoxOk 6 ⟨6923, 7051, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_203 :
    m8a_31bbb_evBoxOk 6 ⟨7051, 7307, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_204 :
    m8a_31bbb_evBoxOk 6 ⟨7307, 7563, 256, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_205 :
    m8a_31bbb_evBoxOk 6 ⟨7563, 7819, 256, 10, 5, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_206 :
    m8a_31bbb_evBoxOk 6 ⟨7819, 8075, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_207 :
    m8a_31bbb_evBoxOk 6 ⟨8075, 8331, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_208 :
    m8a_31bbb_evBoxOk 6 ⟨8331, 8587, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_209 :
    m8a_31bbb_evBoxOk 6 ⟨8587, 8843, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_210 :
    m8a_31bbb_evBoxOk 6 ⟨8843, 9099, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_211 :
    m8a_31bbb_evBoxOk 6 ⟨9099, 9355, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_212 :
    m8a_31bbb_evBoxOk 6 ⟨9355, 9611, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_213 :
    m8a_31bbb_evBoxOk 6 ⟨9611, 9867, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_214 :
    m8a_31bbb_evBoxOk 6 ⟨9867, 10123, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_215 :
    m8a_31bbb_evBoxOk 6 ⟨10123, 10379, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_216 :
    m8a_31bbb_evBoxOk 6 ⟨10379, 10635, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_217 :
    m8a_31bbb_evBoxOk 6 ⟨10635, 10891, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_218 :
    m8a_31bbb_evBoxOk 6 ⟨10891, 11147, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_219 :
    m8a_31bbb_evBoxOk 6 ⟨11147, 11403, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_220 :
    m8a_31bbb_evBoxOk 6 ⟨11403, 11659, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_221 :
    m8a_31bbb_evBoxOk 6 ⟨11659, 11915, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_222 :
    m8a_31bbb_evBoxOk 6 ⟨11915, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      6 48 1
      2235 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      6 48 1
      7 1 (m8a_31bbb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_59 <|
  hr
private theorem m8a_31bbb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      6 48 1
      2715 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      6 48 1
      2235 256 (m8a_31bbb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_119 <|
  hr
private theorem m8a_31bbb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      6 48 1
      4427 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      6 48 1
      2715 256 (m8a_31bbb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_179 <|
  hr
private theorem m8a_31bbb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      6 48 1
      4427 256 m8a_31bbb_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_ev6_222 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8a_31bbb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      6 48 1
      7 1 m8a_31bbb_ev6_boxes = true :=
  m8a_31bbb_ev6_ok_s0 <|
  m8a_31bbb_ev6_ok_s1 <|
  m8a_31bbb_ev6_ok_s2 <|
  m8a_31bbb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
