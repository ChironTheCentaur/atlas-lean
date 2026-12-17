/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S205aCore

/-!
# Mixed Even Chunk 3 for `[0.5177,0.51805]x[1.3945,1.395]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6s2_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_05a_ev6_0 :
    b6s2_05a_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_1 :
    b6s2_05a_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_2 :
    b6s2_05a_evBoxOk 6 ⟨1794, 1795, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_3 :
    b6s2_05a_evBoxOk 6 ⟨1795, 1797, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_4 :
    b6s2_05a_evBoxOk 6 ⟨1797, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_5 :
    b6s2_05a_evBoxOk 6 ⟨1799, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_6 :
    b6s2_05a_evBoxOk 6 ⟨1801, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_7 :
    b6s2_05a_evBoxOk 6 ⟨1803, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_8 :
    b6s2_05a_evBoxOk 6 ⟨1805, 1807, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_9 :
    b6s2_05a_evBoxOk 6 ⟨1807, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_10 :
    b6s2_05a_evBoxOk 6 ⟨1811, 1815, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_11 :
    b6s2_05a_evBoxOk 6 ⟨1815, 1819, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_12 :
    b6s2_05a_evBoxOk 6 ⟨1819, 1823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_13 :
    b6s2_05a_evBoxOk 6 ⟨1823, 1827, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_14 :
    b6s2_05a_evBoxOk 6 ⟨1827, 1831, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_15 :
    b6s2_05a_evBoxOk 6 ⟨1831, 1835, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_16 :
    b6s2_05a_evBoxOk 6 ⟨1835, 1843, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_17 :
    b6s2_05a_evBoxOk 6 ⟨1843, 1851, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_18 :
    b6s2_05a_evBoxOk 6 ⟨1851, 1859, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_19 :
    b6s2_05a_evBoxOk 6 ⟨1859, 1867, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_20 :
    b6s2_05a_evBoxOk 6 ⟨1867, 1875, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_21 :
    b6s2_05a_evBoxOk 6 ⟨1875, 1883, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_22 :
    b6s2_05a_evBoxOk 6 ⟨1883, 1891, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_23 :
    b6s2_05a_evBoxOk 6 ⟨1891, 1899, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_24 :
    b6s2_05a_evBoxOk 6 ⟨1899, 1907, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_25 :
    b6s2_05a_evBoxOk 6 ⟨1907, 1915, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_26 :
    b6s2_05a_evBoxOk 6 ⟨1915, 1923, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_27 :
    b6s2_05a_evBoxOk 6 ⟨1923, 1931, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_28 :
    b6s2_05a_evBoxOk 6 ⟨1931, 1939, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_29 :
    b6s2_05a_evBoxOk 6 ⟨1939, 1947, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_30 :
    b6s2_05a_evBoxOk 6 ⟨1947, 1955, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_31 :
    b6s2_05a_evBoxOk 6 ⟨1955, 1963, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_32 :
    b6s2_05a_evBoxOk 6 ⟨1963, 1971, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_33 :
    b6s2_05a_evBoxOk 6 ⟨1971, 1979, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_34 :
    b6s2_05a_evBoxOk 6 ⟨1979, 1987, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_35 :
    b6s2_05a_evBoxOk 6 ⟨1987, 1995, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_36 :
    b6s2_05a_evBoxOk 6 ⟨1995, 2003, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_37 :
    b6s2_05a_evBoxOk 6 ⟨2003, 2011, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_38 :
    b6s2_05a_evBoxOk 6 ⟨2011, 2019, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_39 :
    b6s2_05a_evBoxOk 6 ⟨2019, 2027, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_40 :
    b6s2_05a_evBoxOk 6 ⟨2027, 2035, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_41 :
    b6s2_05a_evBoxOk 6 ⟨2035, 2043, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_42 :
    b6s2_05a_evBoxOk 6 ⟨2043, 2051, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_43 :
    b6s2_05a_evBoxOk 6 ⟨2051, 2059, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_44 :
    b6s2_05a_evBoxOk 6 ⟨2059, 2067, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_45 :
    b6s2_05a_evBoxOk 6 ⟨2067, 2075, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_46 :
    b6s2_05a_evBoxOk 6 ⟨2075, 2083, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_47 :
    b6s2_05a_evBoxOk 6 ⟨2083, 2091, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_48 :
    b6s2_05a_evBoxOk 6 ⟨2091, 2099, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_49 :
    b6s2_05a_evBoxOk 6 ⟨2099, 2103, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_50 :
    b6s2_05a_evBoxOk 6 ⟨2103, 2107, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_51 :
    b6s2_05a_evBoxOk 6 ⟨2107, 2111, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_52 :
    b6s2_05a_evBoxOk 6 ⟨2111, 2115, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_53 :
    b6s2_05a_evBoxOk 6 ⟨2115, 2119, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_54 :
    b6s2_05a_evBoxOk 6 ⟨2119, 2123, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_55 :
    b6s2_05a_evBoxOk 6 ⟨2123, 2127, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_56 :
    b6s2_05a_evBoxOk 6 ⟨2127, 2131, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_57 :
    b6s2_05a_evBoxOk 6 ⟨2131, 2135, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_58 :
    b6s2_05a_evBoxOk 6 ⟨2135, 2139, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_59 :
    b6s2_05a_evBoxOk 6 ⟨2139, 2143, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_60 :
    b6s2_05a_evBoxOk 6 ⟨2143, 2147, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_61 :
    b6s2_05a_evBoxOk 6 ⟨2147, 2151, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_62 :
    b6s2_05a_evBoxOk 6 ⟨2151, 2155, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_63 :
    b6s2_05a_evBoxOk 6 ⟨2155, 2159, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_64 :
    b6s2_05a_evBoxOk 6 ⟨2159, 2163, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_65 :
    b6s2_05a_evBoxOk 6 ⟨2163, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_66 :
    b6s2_05a_evBoxOk 6 ⟨2167, 2171, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_67 :
    b6s2_05a_evBoxOk 6 ⟨2171, 2175, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_68 :
    b6s2_05a_evBoxOk 6 ⟨2175, 2179, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_69 :
    b6s2_05a_evBoxOk 6 ⟨2179, 2183, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_70 :
    b6s2_05a_evBoxOk 6 ⟨2183, 2187, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_71 :
    b6s2_05a_evBoxOk 6 ⟨2187, 2191, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_72 :
    b6s2_05a_evBoxOk 6 ⟨2191, 2195, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_73 :
    b6s2_05a_evBoxOk 6 ⟨2195, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_74 :
    b6s2_05a_evBoxOk 6 ⟨2199, 2203, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_75 :
    b6s2_05a_evBoxOk 6 ⟨2203, 2211, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_76 :
    b6s2_05a_evBoxOk 6 ⟨2211, 2219, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_77 :
    b6s2_05a_evBoxOk 6 ⟨2219, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_78 :
    b6s2_05a_evBoxOk 6 ⟨2227, 2235, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_79 :
    b6s2_05a_evBoxOk 6 ⟨2235, 2243, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_80 :
    b6s2_05a_evBoxOk 6 ⟨2243, 2251, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_81 :
    b6s2_05a_evBoxOk 6 ⟨2251, 2259, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_82 :
    b6s2_05a_evBoxOk 6 ⟨2259, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_83 :
    b6s2_05a_evBoxOk 6 ⟨2267, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_84 :
    b6s2_05a_evBoxOk 6 ⟨2275, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_85 :
    b6s2_05a_evBoxOk 6 ⟨2283, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_86 :
    b6s2_05a_evBoxOk 6 ⟨2291, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_87 :
    b6s2_05a_evBoxOk 6 ⟨2299, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_88 :
    b6s2_05a_evBoxOk 6 ⟨2307, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_89 :
    b6s2_05a_evBoxOk 6 ⟨2315, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_90 :
    b6s2_05a_evBoxOk 6 ⟨2323, 2331, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_91 :
    b6s2_05a_evBoxOk 6 ⟨2331, 2339, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_92 :
    b6s2_05a_evBoxOk 6 ⟨2339, 2347, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_93 :
    b6s2_05a_evBoxOk 6 ⟨2347, 2355, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_94 :
    b6s2_05a_evBoxOk 6 ⟨2355, 2363, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_95 :
    b6s2_05a_evBoxOk 6 ⟨2363, 2371, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_96 :
    b6s2_05a_evBoxOk 6 ⟨2371, 2379, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_97 :
    b6s2_05a_evBoxOk 6 ⟨2379, 2387, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_98 :
    b6s2_05a_evBoxOk 6 ⟨2387, 2395, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_99 :
    b6s2_05a_evBoxOk 6 ⟨2395, 2403, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_100 :
    b6s2_05a_evBoxOk 6 ⟨2403, 2411, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_101 :
    b6s2_05a_evBoxOk 6 ⟨2411, 2419, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_102 :
    b6s2_05a_evBoxOk 6 ⟨2419, 2427, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_103 :
    b6s2_05a_evBoxOk 6 ⟨2427, 2435, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_104 :
    b6s2_05a_evBoxOk 6 ⟨2435, 2443, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_105 :
    b6s2_05a_evBoxOk 6 ⟨2443, 2451, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_106 :
    b6s2_05a_evBoxOk 6 ⟨2451, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_107 :
    b6s2_05a_evBoxOk 6 ⟨2459, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_108 :
    b6s2_05a_evBoxOk 6 ⟨2467, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_109 :
    b6s2_05a_evBoxOk 6 ⟨2475, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_110 :
    b6s2_05a_evBoxOk 6 ⟨2483, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_111 :
    b6s2_05a_evBoxOk 6 ⟨2491, 2499, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_112 :
    b6s2_05a_evBoxOk 6 ⟨2499, 2507, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_113 :
    b6s2_05a_evBoxOk 6 ⟨2507, 2515, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_114 :
    b6s2_05a_evBoxOk 6 ⟨2515, 2523, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_115 :
    b6s2_05a_evBoxOk 6 ⟨2523, 2531, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_116 :
    b6s2_05a_evBoxOk 6 ⟨2531, 2539, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_117 :
    b6s2_05a_evBoxOk 6 ⟨2539, 2547, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_118 :
    b6s2_05a_evBoxOk 6 ⟨2547, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_119 :
    b6s2_05a_evBoxOk 6 ⟨2555, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_120 :
    b6s2_05a_evBoxOk 6 ⟨2563, 2571, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_121 :
    b6s2_05a_evBoxOk 6 ⟨2571, 2579, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_122 :
    b6s2_05a_evBoxOk 6 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_123 :
    b6s2_05a_evBoxOk 6 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_124 :
    b6s2_05a_evBoxOk 6 ⟨2587, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_125 :
    b6s2_05a_evBoxOk 6 ⟨2591, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_126 :
    b6s2_05a_evBoxOk 6 ⟨2595, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_127 :
    b6s2_05a_evBoxOk 6 ⟨2599, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_128 :
    b6s2_05a_evBoxOk 6 ⟨2603, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_129 :
    b6s2_05a_evBoxOk 6 ⟨2607, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_130 :
    b6s2_05a_evBoxOk 6 ⟨2611, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_131 :
    b6s2_05a_evBoxOk 6 ⟨2615, 2619, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_132 :
    b6s2_05a_evBoxOk 6 ⟨2619, 2623, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_133 :
    b6s2_05a_evBoxOk 6 ⟨2623, 2627, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_134 :
    b6s2_05a_evBoxOk 6 ⟨2627, 2631, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_135 :
    b6s2_05a_evBoxOk 6 ⟨2631, 2635, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_136 :
    b6s2_05a_evBoxOk 6 ⟨2635, 2639, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_137 :
    b6s2_05a_evBoxOk 6 ⟨2639, 2643, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_138 :
    b6s2_05a_evBoxOk 6 ⟨2643, 2647, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_139 :
    b6s2_05a_evBoxOk 6 ⟨2647, 2649, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_140 :
    b6s2_05a_evBoxOk 6 ⟨2649, 2651, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_141 :
    b6s2_05a_evBoxOk 6 ⟨2651, 2653, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_142 :
    b6s2_05a_evBoxOk 6 ⟨2653, 2655, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_143 :
    b6s2_05a_evBoxOk 6 ⟨2655, 2657, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_144 :
    b6s2_05a_evBoxOk 6 ⟨2657, 2659, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_145 :
    b6s2_05a_evBoxOk 6 ⟨2659, 2661, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_146 :
    b6s2_05a_evBoxOk 6 ⟨2661, 2663, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_147 :
    b6s2_05a_evBoxOk 6 ⟨2663, 2665, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_148 :
    b6s2_05a_evBoxOk 6 ⟨2665, 2667, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_149 :
    b6s2_05a_evBoxOk 6 ⟨2667, 2671, 256, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_150 :
    b6s2_05a_evBoxOk 6 ⟨2671, 2675, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_151 :
    b6s2_05a_evBoxOk 6 ⟨2675, 2679, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_152 :
    b6s2_05a_evBoxOk 6 ⟨2679, 2683, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_153 :
    b6s2_05a_evBoxOk 6 ⟨2683, 2687, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_154 :
    b6s2_05a_evBoxOk 6 ⟨2687, 2691, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_155 :
    b6s2_05a_evBoxOk 6 ⟨2691, 2695, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_156 :
    b6s2_05a_evBoxOk 6 ⟨2695, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_157 :
    b6s2_05a_evBoxOk 6 ⟨2699, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_158 :
    b6s2_05a_evBoxOk 6 ⟨2703, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_159 :
    b6s2_05a_evBoxOk 6 ⟨2707, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_160 :
    b6s2_05a_evBoxOk 6 ⟨2711, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_161 :
    b6s2_05a_evBoxOk 6 ⟨2715, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_162 :
    b6s2_05a_evBoxOk 6 ⟨2719, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_163 :
    b6s2_05a_evBoxOk 6 ⟨2723, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_164 :
    b6s2_05a_evBoxOk 6 ⟨2727, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_165 :
    b6s2_05a_evBoxOk 6 ⟨2731, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_166 :
    b6s2_05a_evBoxOk 6 ⟨2735, 2743, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_167 :
    b6s2_05a_evBoxOk 6 ⟨2743, 2751, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_168 :
    b6s2_05a_evBoxOk 6 ⟨2751, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_169 :
    b6s2_05a_evBoxOk 6 ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_170 :
    b6s2_05a_evBoxOk 6 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_171 :
    b6s2_05a_evBoxOk 6 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_172 :
    b6s2_05a_evBoxOk 6 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_173 :
    b6s2_05a_evBoxOk 6 ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_174 :
    b6s2_05a_evBoxOk 6 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_175 :
    b6s2_05a_evBoxOk 6 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_176 :
    b6s2_05a_evBoxOk 6 ⟨2815, 2823, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_177 :
    b6s2_05a_evBoxOk 6 ⟨2823, 2831, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_178 :
    b6s2_05a_evBoxOk 6 ⟨2831, 2839, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_179 :
    b6s2_05a_evBoxOk 6 ⟨2839, 2847, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_180 :
    b6s2_05a_evBoxOk 6 ⟨2847, 2855, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_181 :
    b6s2_05a_evBoxOk 6 ⟨2855, 2863, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_182 :
    b6s2_05a_evBoxOk 6 ⟨2863, 2871, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_183 :
    b6s2_05a_evBoxOk 6 ⟨2871, 2879, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_184 :
    b6s2_05a_evBoxOk 6 ⟨2879, 2887, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_185 :
    b6s2_05a_evBoxOk 6 ⟨2887, 2895, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_186 :
    b6s2_05a_evBoxOk 6 ⟨2895, 2911, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_187 :
    b6s2_05a_evBoxOk 6 ⟨2911, 2927, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_188 :
    b6s2_05a_evBoxOk 6 ⟨2927, 2943, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_189 :
    b6s2_05a_evBoxOk 6 ⟨2943, 2959, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_190 :
    b6s2_05a_evBoxOk 6 ⟨2959, 2975, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_191 :
    b6s2_05a_evBoxOk 6 ⟨2975, 2991, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_192 :
    b6s2_05a_evBoxOk 6 ⟨2991, 3007, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_193 :
    b6s2_05a_evBoxOk 6 ⟨3007, 3023, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_194 :
    b6s2_05a_evBoxOk 6 ⟨3023, 3039, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_195 :
    b6s2_05a_evBoxOk 6 ⟨3039, 3055, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_196 :
    b6s2_05a_evBoxOk 6 ⟨3055, 3071, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_197 :
    b6s2_05a_evBoxOk 6 ⟨3071, 3087, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_198 :
    b6s2_05a_evBoxOk 6 ⟨3087, 3103, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_199 :
    b6s2_05a_evBoxOk 6 ⟨3103, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_200 :
    b6s2_05a_evBoxOk 6 ⟨3119, 3135, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_201 :
    b6s2_05a_evBoxOk 6 ⟨3135, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_202 :
    b6s2_05a_evBoxOk 6 ⟨3151, 3167, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_203 :
    b6s2_05a_evBoxOk 6 ⟨3167, 3183, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_204 :
    b6s2_05a_evBoxOk 6 ⟨3183, 3199, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_205 :
    b6s2_05a_evBoxOk 6 ⟨3199, 3215, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_206 :
    b6s2_05a_evBoxOk 6 ⟨3215, 3231, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_207 :
    b6s2_05a_evBoxOk 6 ⟨3231, 3247, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_208 :
    b6s2_05a_evBoxOk 6 ⟨3247, 3263, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_209 :
    b6s2_05a_evBoxOk 6 ⟨3263, 3279, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_210 :
    b6s2_05a_evBoxOk 6 ⟨3279, 3311, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_211 :
    b6s2_05a_evBoxOk 6 ⟨3311, 3343, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_212 :
    b6s2_05a_evBoxOk 6 ⟨3343, 3375, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_213 :
    b6s2_05a_evBoxOk 6 ⟨3375, 3407, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_214 :
    b6s2_05a_evBoxOk 6 ⟨3407, 3439, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_215 :
    b6s2_05a_evBoxOk 6 ⟨3439, 3471, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_216 :
    b6s2_05a_evBoxOk 6 ⟨3471, 3503, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_217 :
    b6s2_05a_evBoxOk 6 ⟨3503, 3535, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_218 :
    b6s2_05a_evBoxOk 6 ⟨3535, 3567, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_219 :
    b6s2_05a_evBoxOk 6 ⟨3567, 3599, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_220 :
    b6s2_05a_evBoxOk 6 ⟨3599, 3631, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_221 :
    b6s2_05a_evBoxOk 6 ⟨3631, 3663, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_222 :
    b6s2_05a_evBoxOk 6 ⟨3663, 3695, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_223 :
    b6s2_05a_evBoxOk 6 ⟨3695, 3727, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_224 :
    b6s2_05a_evBoxOk 6 ⟨3727, 3759, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_225 :
    b6s2_05a_evBoxOk 6 ⟨3759, 3791, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_226 :
    b6s2_05a_evBoxOk 6 ⟨3791, 3823, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_227 :
    b6s2_05a_evBoxOk 6 ⟨3823, 3855, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_228 :
    b6s2_05a_evBoxOk 6 ⟨3855, 3887, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_229 :
    b6s2_05a_evBoxOk 6 ⟨3887, 3919, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_230 :
    b6s2_05a_evBoxOk 6 ⟨3919, 3951, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_231 :
    b6s2_05a_evBoxOk 6 ⟨3951, 3983, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_232 :
    b6s2_05a_evBoxOk 6 ⟨3983, 4015, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_233 :
    b6s2_05a_evBoxOk 6 ⟨4015, 4079, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_234 :
    b6s2_05a_evBoxOk 6 ⟨4079, 4143, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_235 :
    b6s2_05a_evBoxOk 6 ⟨4143, 4207, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_236 :
    b6s2_05a_evBoxOk 6 ⟨4207, 4271, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_237 :
    b6s2_05a_evBoxOk 6 ⟨4271, 4335, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_238 :
    b6s2_05a_evBoxOk 6 ⟨4335, 4399, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_239 :
    b6s2_05a_evBoxOk 6 ⟨4399, 4463, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_240 :
    b6s2_05a_evBoxOk 6 ⟨4463, 4527, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_241 :
    b6s2_05a_evBoxOk 6 ⟨4527, 4591, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_242 :
    b6s2_05a_evBoxOk 6 ⟨4591, 4655, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_243 :
    b6s2_05a_evBoxOk 6 ⟨4655, 4719, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_244 :
    b6s2_05a_evBoxOk 6 ⟨4719, 4783, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_245 :
    b6s2_05a_evBoxOk 6 ⟨4783, 4847, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_246 :
    b6s2_05a_evBoxOk 6 ⟨4847, 4911, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_247 :
    b6s2_05a_evBoxOk 6 ⟨4911, 4975, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_248 :
    b6s2_05a_evBoxOk 6 ⟨4975, 5039, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_249 :
    b6s2_05a_evBoxOk 6 ⟨5039, 5103, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_250 :
    b6s2_05a_evBoxOk 6 ⟨5103, 5167, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_251 :
    b6s2_05a_evBoxOk 6 ⟨5167, 5295, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_252 :
    b6s2_05a_evBoxOk 6 ⟨5295, 5423, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_253 :
    b6s2_05a_evBoxOk 6 ⟨5423, 5551, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_254 :
    b6s2_05a_evBoxOk 6 ⟨5551, 5679, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_255 :
    b6s2_05a_evBoxOk 6 ⟨5679, 5807, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_256 :
    b6s2_05a_evBoxOk 6 ⟨5807, 5935, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_257 :
    b6s2_05a_evBoxOk 6 ⟨5935, 6063, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_258 :
    b6s2_05a_evBoxOk 6 ⟨6063, 6191, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_259 :
    b6s2_05a_evBoxOk 6 ⟨6191, 6319, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_260 :
    b6s2_05a_evBoxOk 6 ⟨6319, 6447, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_261 :
    b6s2_05a_evBoxOk 6 ⟨6447, 6575, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_262 :
    b6s2_05a_evBoxOk 6 ⟨6575, 6703, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_263 :
    b6s2_05a_evBoxOk 6 ⟨6703, 6831, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_264 :
    b6s2_05a_evBoxOk 6 ⟨6831, 6959, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_265 :
    b6s2_05a_evBoxOk 6 ⟨6959, 7087, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_266 :
    b6s2_05a_evBoxOk 6 ⟨7087, 7215, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_267 :
    b6s2_05a_evBoxOk 6 ⟨7215, 7343, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_268 :
    b6s2_05a_evBoxOk 6 ⟨7343, 7471, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_269 :
    b6s2_05a_evBoxOk 6 ⟨7471, 7727, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_270 :
    b6s2_05a_evBoxOk 6 ⟨7727, 7983, 256, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_271 :
    b6s2_05a_evBoxOk 6 ⟨7983, 8239, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_272 :
    b6s2_05a_evBoxOk 6 ⟨8239, 8495, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_273 :
    b6s2_05a_evBoxOk 6 ⟨8495, 8751, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_274 :
    b6s2_05a_evBoxOk 6 ⟨8751, 9007, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_275 :
    b6s2_05a_evBoxOk 6 ⟨9007, 9263, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_276 :
    b6s2_05a_evBoxOk 6 ⟨9263, 9519, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_277 :
    b6s2_05a_evBoxOk 6 ⟨9519, 9775, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_278 :
    b6s2_05a_evBoxOk 6 ⟨9775, 10031, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_279 :
    b6s2_05a_evBoxOk 6 ⟨10031, 10287, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_280 :
    b6s2_05a_evBoxOk 6 ⟨10287, 10543, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_281 :
    b6s2_05a_evBoxOk 6 ⟨10543, 10799, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_282 :
    b6s2_05a_evBoxOk 6 ⟨10799, 11055, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_283 :
    b6s2_05a_evBoxOk 6 ⟨11055, 11311, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_284 :
    b6s2_05a_evBoxOk 6 ⟨11311, 11567, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_285 :
    b6s2_05a_evBoxOk 6 ⟨11567, 11823, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_286 :
    b6s2_05a_evBoxOk 6 ⟨11823, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6s2_05a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_m11 b6s2_05a_m12 b6s2_05a_m22
      b6s2_05a_m11Col b6s2_05a_m12Col b6s2_05a_m22Col
      b6s2_05a_hsI b6s2_05a_hσI b6s2_05a_heI
      6 48 1
      2143 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_m11 b6s2_05a_m12 b6s2_05a_m22
      b6s2_05a_m11Col b6s2_05a_m12Col b6s2_05a_m22Col
      b6s2_05a_hsI b6s2_05a_hσI b6s2_05a_heI
      6 48 1
      7 1 (b6s2_05a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_59 <|
  hr
private theorem b6s2_05a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_m11 b6s2_05a_m12 b6s2_05a_m22
      b6s2_05a_m11Col b6s2_05a_m12Col b6s2_05a_m22Col
      b6s2_05a_hsI b6s2_05a_hσI b6s2_05a_heI
      6 48 1
      2563 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_m11 b6s2_05a_m12 b6s2_05a_m22
      b6s2_05a_m11Col b6s2_05a_m12Col b6s2_05a_m22Col
      b6s2_05a_hsI b6s2_05a_hσI b6s2_05a_heI
      6 48 1
      2143 256 (b6s2_05a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_119 <|
  hr
private theorem b6s2_05a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_m11 b6s2_05a_m12 b6s2_05a_m22
      b6s2_05a_m11Col b6s2_05a_m12Col b6s2_05a_m22Col
      b6s2_05a_hsI b6s2_05a_hσI b6s2_05a_heI
      6 48 1
      2847 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_m11 b6s2_05a_m12 b6s2_05a_m22
      b6s2_05a_m11Col b6s2_05a_m12Col b6s2_05a_m22Col
      b6s2_05a_hsI b6s2_05a_hσI b6s2_05a_heI
      6 48 1
      2563 256 (b6s2_05a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_179 <|
  hr
private theorem b6s2_05a_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_m11 b6s2_05a_m12 b6s2_05a_m22
      b6s2_05a_m11Col b6s2_05a_m12Col b6s2_05a_m22Col
      b6s2_05a_hsI b6s2_05a_hσI b6s2_05a_heI
      6 48 1
      4463 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_m11 b6s2_05a_m12 b6s2_05a_m22
      b6s2_05a_m11Col b6s2_05a_m12Col b6s2_05a_m22Col
      b6s2_05a_hsI b6s2_05a_hσI b6s2_05a_heI
      6 48 1
      2847 256 (b6s2_05a_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_239 <|
  hr
private theorem b6s2_05a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_m11 b6s2_05a_m12 b6s2_05a_m22
      b6s2_05a_m11Col b6s2_05a_m12Col b6s2_05a_m22Col
      b6s2_05a_hsI b6s2_05a_hσI b6s2_05a_heI
      6 48 1
      4463 256 b6s2_05a_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2_05a_ev6_286 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6s2_05a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05a_m11 b6s2_05a_m12 b6s2_05a_m22
      b6s2_05a_m11Col b6s2_05a_m12Col b6s2_05a_m22Col
      b6s2_05a_hsI b6s2_05a_hσI b6s2_05a_heI
      6 48 1
      7 1 b6s2_05a_ev6_boxes = true :=
  b6s2_05a_ev6_ok_s0 <|
  b6s2_05a_ev6_ok_s1 <|
  b6s2_05a_ev6_ok_s2 <|
  b6s2_05a_ev6_ok_s3 <|
  b6s2_05a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
