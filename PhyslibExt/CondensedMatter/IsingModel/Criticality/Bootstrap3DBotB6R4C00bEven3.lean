/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C00bCore

/-!
# Mixed Even Chunk 3 for `[0.517175,0.51735]x[1.3986,1.3988]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r4c_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_00b_ev6_0 :
    b6r4c_00b_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_1 :
    b6r4c_00b_evBoxOk 6 ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_2 :
    b6r4c_00b_evBoxOk 6 ⟨1795, 1796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_3 :
    b6r4c_00b_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_4 :
    b6r4c_00b_evBoxOk 6 ⟨1797, 1798, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_5 :
    b6r4c_00b_evBoxOk 6 ⟨1798, 1799, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_6 :
    b6r4c_00b_evBoxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_7 :
    b6r4c_00b_evBoxOk 6 ⟨1800, 1801, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_8 :
    b6r4c_00b_evBoxOk 6 ⟨1801, 1802, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_9 :
    b6r4c_00b_evBoxOk 6 ⟨1802, 1803, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_10 :
    b6r4c_00b_evBoxOk 6 ⟨1803, 1805, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_11 :
    b6r4c_00b_evBoxOk 6 ⟨1805, 1807, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_12 :
    b6r4c_00b_evBoxOk 6 ⟨1807, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_13 :
    b6r4c_00b_evBoxOk 6 ⟨1809, 1811, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_14 :
    b6r4c_00b_evBoxOk 6 ⟨1811, 1815, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_15 :
    b6r4c_00b_evBoxOk 6 ⟨1815, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_16 :
    b6r4c_00b_evBoxOk 6 ⟨1819, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_17 :
    b6r4c_00b_evBoxOk 6 ⟨1823, 1827, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_18 :
    b6r4c_00b_evBoxOk 6 ⟨1827, 1831, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_19 :
    b6r4c_00b_evBoxOk 6 ⟨1831, 1835, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_20 :
    b6r4c_00b_evBoxOk 6 ⟨1835, 1839, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_21 :
    b6r4c_00b_evBoxOk 6 ⟨1839, 1847, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_22 :
    b6r4c_00b_evBoxOk 6 ⟨1847, 1855, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_23 :
    b6r4c_00b_evBoxOk 6 ⟨1855, 1863, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_24 :
    b6r4c_00b_evBoxOk 6 ⟨1863, 1871, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_25 :
    b6r4c_00b_evBoxOk 6 ⟨1871, 1879, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_26 :
    b6r4c_00b_evBoxOk 6 ⟨1879, 1887, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_27 :
    b6r4c_00b_evBoxOk 6 ⟨1887, 1895, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_28 :
    b6r4c_00b_evBoxOk 6 ⟨1895, 1903, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_29 :
    b6r4c_00b_evBoxOk 6 ⟨1903, 1911, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_30 :
    b6r4c_00b_evBoxOk 6 ⟨1911, 1919, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_31 :
    b6r4c_00b_evBoxOk 6 ⟨1919, 1927, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_32 :
    b6r4c_00b_evBoxOk 6 ⟨1927, 1935, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_33 :
    b6r4c_00b_evBoxOk 6 ⟨1935, 1943, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_34 :
    b6r4c_00b_evBoxOk 6 ⟨1943, 1951, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_35 :
    b6r4c_00b_evBoxOk 6 ⟨1951, 1959, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_36 :
    b6r4c_00b_evBoxOk 6 ⟨1959, 1967, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_37 :
    b6r4c_00b_evBoxOk 6 ⟨1967, 1975, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_38 :
    b6r4c_00b_evBoxOk 6 ⟨1975, 1983, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_39 :
    b6r4c_00b_evBoxOk 6 ⟨1983, 1991, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_40 :
    b6r4c_00b_evBoxOk 6 ⟨1991, 1999, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_41 :
    b6r4c_00b_evBoxOk 6 ⟨1999, 2007, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_42 :
    b6r4c_00b_evBoxOk 6 ⟨2007, 2015, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_43 :
    b6r4c_00b_evBoxOk 6 ⟨2015, 2023, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_44 :
    b6r4c_00b_evBoxOk 6 ⟨2023, 2031, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_45 :
    b6r4c_00b_evBoxOk 6 ⟨2031, 2039, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_46 :
    b6r4c_00b_evBoxOk 6 ⟨2039, 2047, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_47 :
    b6r4c_00b_evBoxOk 6 ⟨2047, 2055, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_48 :
    b6r4c_00b_evBoxOk 6 ⟨2055, 2063, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_49 :
    b6r4c_00b_evBoxOk 6 ⟨2063, 2071, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_50 :
    b6r4c_00b_evBoxOk 6 ⟨2071, 2079, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_51 :
    b6r4c_00b_evBoxOk 6 ⟨2079, 2087, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_52 :
    b6r4c_00b_evBoxOk 6 ⟨2087, 2095, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_53 :
    b6r4c_00b_evBoxOk 6 ⟨2095, 2103, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_54 :
    b6r4c_00b_evBoxOk 6 ⟨2103, 2111, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_55 :
    b6r4c_00b_evBoxOk 6 ⟨2111, 2119, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_56 :
    b6r4c_00b_evBoxOk 6 ⟨2119, 2123, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_57 :
    b6r4c_00b_evBoxOk 6 ⟨2123, 2127, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_58 :
    b6r4c_00b_evBoxOk 6 ⟨2127, 2131, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_59 :
    b6r4c_00b_evBoxOk 6 ⟨2131, 2135, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_60 :
    b6r4c_00b_evBoxOk 6 ⟨2135, 2139, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_61 :
    b6r4c_00b_evBoxOk 6 ⟨2139, 2143, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_62 :
    b6r4c_00b_evBoxOk 6 ⟨2143, 2147, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_63 :
    b6r4c_00b_evBoxOk 6 ⟨2147, 2151, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_64 :
    b6r4c_00b_evBoxOk 6 ⟨2151, 2155, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_65 :
    b6r4c_00b_evBoxOk 6 ⟨2155, 2159, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_66 :
    b6r4c_00b_evBoxOk 6 ⟨2159, 2163, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_67 :
    b6r4c_00b_evBoxOk 6 ⟨2163, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_68 :
    b6r4c_00b_evBoxOk 6 ⟨2167, 2171, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_69 :
    b6r4c_00b_evBoxOk 6 ⟨2171, 2175, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_70 :
    b6r4c_00b_evBoxOk 6 ⟨2175, 2179, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_71 :
    b6r4c_00b_evBoxOk 6 ⟨2179, 2183, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_72 :
    b6r4c_00b_evBoxOk 6 ⟨2183, 2187, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_73 :
    b6r4c_00b_evBoxOk 6 ⟨2187, 2189, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_74 :
    b6r4c_00b_evBoxOk 6 ⟨2189, 2191, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_75 :
    b6r4c_00b_evBoxOk 6 ⟨2191, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_76 :
    b6r4c_00b_evBoxOk 6 ⟨2193, 2195, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_77 :
    b6r4c_00b_evBoxOk 6 ⟨2195, 2197, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_78 :
    b6r4c_00b_evBoxOk 6 ⟨2197, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_79 :
    b6r4c_00b_evBoxOk 6 ⟨2199, 2201, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_80 :
    b6r4c_00b_evBoxOk 6 ⟨2201, 2203, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_81 :
    b6r4c_00b_evBoxOk 6 ⟨2203, 2205, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_82 :
    b6r4c_00b_evBoxOk 6 ⟨2205, 2207, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_83 :
    b6r4c_00b_evBoxOk 6 ⟨2207, 2209, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_84 :
    b6r4c_00b_evBoxOk 6 ⟨2209, 2211, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_85 :
    b6r4c_00b_evBoxOk 6 ⟨2211, 2213, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_86 :
    b6r4c_00b_evBoxOk 6 ⟨2213, 2215, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_87 :
    b6r4c_00b_evBoxOk 6 ⟨2215, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_88 :
    b6r4c_00b_evBoxOk 6 ⟨2217, 2219, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_89 :
    b6r4c_00b_evBoxOk 6 ⟨2219, 2221, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_90 :
    b6r4c_00b_evBoxOk 6 ⟨2221, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_91 :
    b6r4c_00b_evBoxOk 6 ⟨2223, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_92 :
    b6r4c_00b_evBoxOk 6 ⟨2225, 2229, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_93 :
    b6r4c_00b_evBoxOk 6 ⟨2229, 2233, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_94 :
    b6r4c_00b_evBoxOk 6 ⟨2233, 2237, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_95 :
    b6r4c_00b_evBoxOk 6 ⟨2237, 2241, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_96 :
    b6r4c_00b_evBoxOk 6 ⟨2241, 2245, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_97 :
    b6r4c_00b_evBoxOk 6 ⟨2245, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_98 :
    b6r4c_00b_evBoxOk 6 ⟨2249, 2253, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_99 :
    b6r4c_00b_evBoxOk 6 ⟨2253, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_100 :
    b6r4c_00b_evBoxOk 6 ⟨2257, 2261, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_101 :
    b6r4c_00b_evBoxOk 6 ⟨2261, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_102 :
    b6r4c_00b_evBoxOk 6 ⟨2265, 2269, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_103 :
    b6r4c_00b_evBoxOk 6 ⟨2269, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_104 :
    b6r4c_00b_evBoxOk 6 ⟨2273, 2277, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_105 :
    b6r4c_00b_evBoxOk 6 ⟨2277, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_106 :
    b6r4c_00b_evBoxOk 6 ⟨2281, 2289, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_107 :
    b6r4c_00b_evBoxOk 6 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_108 :
    b6r4c_00b_evBoxOk 6 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_109 :
    b6r4c_00b_evBoxOk 6 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_110 :
    b6r4c_00b_evBoxOk 6 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_111 :
    b6r4c_00b_evBoxOk 6 ⟨2321, 2329, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_112 :
    b6r4c_00b_evBoxOk 6 ⟨2329, 2337, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_113 :
    b6r4c_00b_evBoxOk 6 ⟨2337, 2345, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_114 :
    b6r4c_00b_evBoxOk 6 ⟨2345, 2353, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_115 :
    b6r4c_00b_evBoxOk 6 ⟨2353, 2361, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_116 :
    b6r4c_00b_evBoxOk 6 ⟨2361, 2369, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_117 :
    b6r4c_00b_evBoxOk 6 ⟨2369, 2377, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_118 :
    b6r4c_00b_evBoxOk 6 ⟨2377, 2385, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_119 :
    b6r4c_00b_evBoxOk 6 ⟨2385, 2393, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_120 :
    b6r4c_00b_evBoxOk 6 ⟨2393, 2401, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_121 :
    b6r4c_00b_evBoxOk 6 ⟨2401, 2409, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_122 :
    b6r4c_00b_evBoxOk 6 ⟨2409, 2417, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_123 :
    b6r4c_00b_evBoxOk 6 ⟨2417, 2425, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_124 :
    b6r4c_00b_evBoxOk 6 ⟨2425, 2433, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_125 :
    b6r4c_00b_evBoxOk 6 ⟨2433, 2441, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_126 :
    b6r4c_00b_evBoxOk 6 ⟨2441, 2449, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_127 :
    b6r4c_00b_evBoxOk 6 ⟨2449, 2457, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_128 :
    b6r4c_00b_evBoxOk 6 ⟨2457, 2465, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_129 :
    b6r4c_00b_evBoxOk 6 ⟨2465, 2473, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_130 :
    b6r4c_00b_evBoxOk 6 ⟨2473, 2481, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_131 :
    b6r4c_00b_evBoxOk 6 ⟨2481, 2489, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_132 :
    b6r4c_00b_evBoxOk 6 ⟨2489, 2497, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_133 :
    b6r4c_00b_evBoxOk 6 ⟨2497, 2505, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_134 :
    b6r4c_00b_evBoxOk 6 ⟨2505, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_135 :
    b6r4c_00b_evBoxOk 6 ⟨2513, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_136 :
    b6r4c_00b_evBoxOk 6 ⟨2521, 2525, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_137 :
    b6r4c_00b_evBoxOk 6 ⟨2525, 2529, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_138 :
    b6r4c_00b_evBoxOk 6 ⟨2529, 2533, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_139 :
    b6r4c_00b_evBoxOk 6 ⟨2533, 2537, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_140 :
    b6r4c_00b_evBoxOk 6 ⟨2537, 2541, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_141 :
    b6r4c_00b_evBoxOk 6 ⟨2541, 2545, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_142 :
    b6r4c_00b_evBoxOk 6 ⟨2545, 2549, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_143 :
    b6r4c_00b_evBoxOk 6 ⟨2549, 2553, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_144 :
    b6r4c_00b_evBoxOk 6 ⟨2553, 2557, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_145 :
    b6r4c_00b_evBoxOk 6 ⟨2557, 2561, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_146 :
    b6r4c_00b_evBoxOk 6 ⟨2561, 2565, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_147 :
    b6r4c_00b_evBoxOk 6 ⟨2565, 2569, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_148 :
    b6r4c_00b_evBoxOk 6 ⟨2569, 2573, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_149 :
    b6r4c_00b_evBoxOk 6 ⟨2573, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_150 :
    b6r4c_00b_evBoxOk 6 ⟨2575, 2577, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_151 :
    b6r4c_00b_evBoxOk 6 ⟨2577, 2579, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_152 :
    b6r4c_00b_evBoxOk 6 ⟨2579, 2581, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_153 :
    b6r4c_00b_evBoxOk 6 ⟨2581, 2583, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_154 :
    b6r4c_00b_evBoxOk 6 ⟨2583, 2585, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_155 :
    b6r4c_00b_evBoxOk 6 ⟨2585, 2587, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_156 :
    b6r4c_00b_evBoxOk 6 ⟨2587, 2589, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_157 :
    b6r4c_00b_evBoxOk 6 ⟨2589, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_158 :
    b6r4c_00b_evBoxOk 6 ⟨2591, 2593, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_159 :
    b6r4c_00b_evBoxOk 6 ⟨2593, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_160 :
    b6r4c_00b_evBoxOk 6 ⟨2595, 2597, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_161 :
    b6r4c_00b_evBoxOk 6 ⟨2597, 2599, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_162 :
    b6r4c_00b_evBoxOk 6 ⟨2599, 2601, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_163 :
    b6r4c_00b_evBoxOk 6 ⟨2601, 2603, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_164 :
    b6r4c_00b_evBoxOk 6 ⟨2603, 2605, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_165 :
    b6r4c_00b_evBoxOk 6 ⟨2605, 2607, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_166 :
    b6r4c_00b_evBoxOk 6 ⟨2607, 2609, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_167 :
    b6r4c_00b_evBoxOk 6 ⟨2609, 2611, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_168 :
    b6r4c_00b_evBoxOk 6 ⟨2611, 2613, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_169 :
    b6r4c_00b_evBoxOk 6 ⟨2613, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_170 :
    b6r4c_00b_evBoxOk 6 ⟨2615, 2617, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_171 :
    b6r4c_00b_evBoxOk 6 ⟨2617, 2621, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_172 :
    b6r4c_00b_evBoxOk 6 ⟨2621, 2625, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_173 :
    b6r4c_00b_evBoxOk 6 ⟨2625, 2629, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_174 :
    b6r4c_00b_evBoxOk 6 ⟨2629, 2633, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_175 :
    b6r4c_00b_evBoxOk 6 ⟨2633, 2637, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_176 :
    b6r4c_00b_evBoxOk 6 ⟨2637, 2641, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_177 :
    b6r4c_00b_evBoxOk 6 ⟨2641, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_178 :
    b6r4c_00b_evBoxOk 6 ⟨2645, 2649, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_179 :
    b6r4c_00b_evBoxOk 6 ⟨2649, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_180 :
    b6r4c_00b_evBoxOk 6 ⟨2653, 2657, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_181 :
    b6r4c_00b_evBoxOk 6 ⟨2657, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_182 :
    b6r4c_00b_evBoxOk 6 ⟨2661, 2665, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_183 :
    b6r4c_00b_evBoxOk 6 ⟨2665, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_184 :
    b6r4c_00b_evBoxOk 6 ⟨2669, 2677, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_185 :
    b6r4c_00b_evBoxOk 6 ⟨2677, 2685, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_186 :
    b6r4c_00b_evBoxOk 6 ⟨2685, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_187 :
    b6r4c_00b_evBoxOk 6 ⟨2693, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_188 :
    b6r4c_00b_evBoxOk 6 ⟨2701, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_189 :
    b6r4c_00b_evBoxOk 6 ⟨2709, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_190 :
    b6r4c_00b_evBoxOk 6 ⟨2717, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_191 :
    b6r4c_00b_evBoxOk 6 ⟨2725, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_192 :
    b6r4c_00b_evBoxOk 6 ⟨2733, 2741, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_193 :
    b6r4c_00b_evBoxOk 6 ⟨2741, 2749, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_194 :
    b6r4c_00b_evBoxOk 6 ⟨2749, 2757, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_195 :
    b6r4c_00b_evBoxOk 6 ⟨2757, 2765, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_196 :
    b6r4c_00b_evBoxOk 6 ⟨2765, 2773, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_197 :
    b6r4c_00b_evBoxOk 6 ⟨2773, 2781, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_198 :
    b6r4c_00b_evBoxOk 6 ⟨2781, 2789, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_199 :
    b6r4c_00b_evBoxOk 6 ⟨2789, 2797, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_200 :
    b6r4c_00b_evBoxOk 6 ⟨2797, 2805, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_201 :
    b6r4c_00b_evBoxOk 6 ⟨2805, 2821, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_202 :
    b6r4c_00b_evBoxOk 6 ⟨2821, 2837, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_203 :
    b6r4c_00b_evBoxOk 6 ⟨2837, 2853, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_204 :
    b6r4c_00b_evBoxOk 6 ⟨2853, 2869, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_205 :
    b6r4c_00b_evBoxOk 6 ⟨2869, 2885, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_206 :
    b6r4c_00b_evBoxOk 6 ⟨2885, 2901, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_207 :
    b6r4c_00b_evBoxOk 6 ⟨2901, 2917, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_208 :
    b6r4c_00b_evBoxOk 6 ⟨2917, 2933, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_209 :
    b6r4c_00b_evBoxOk 6 ⟨2933, 2949, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_210 :
    b6r4c_00b_evBoxOk 6 ⟨2949, 2965, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_211 :
    b6r4c_00b_evBoxOk 6 ⟨2965, 2981, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_212 :
    b6r4c_00b_evBoxOk 6 ⟨2981, 2997, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_213 :
    b6r4c_00b_evBoxOk 6 ⟨2997, 3013, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_214 :
    b6r4c_00b_evBoxOk 6 ⟨3013, 3029, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_215 :
    b6r4c_00b_evBoxOk 6 ⟨3029, 3045, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_216 :
    b6r4c_00b_evBoxOk 6 ⟨3045, 3061, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_217 :
    b6r4c_00b_evBoxOk 6 ⟨3061, 3077, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_218 :
    b6r4c_00b_evBoxOk 6 ⟨3077, 3093, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_219 :
    b6r4c_00b_evBoxOk 6 ⟨3093, 3109, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_220 :
    b6r4c_00b_evBoxOk 6 ⟨3109, 3125, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_221 :
    b6r4c_00b_evBoxOk 6 ⟨3125, 3141, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_222 :
    b6r4c_00b_evBoxOk 6 ⟨3141, 3157, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_223 :
    b6r4c_00b_evBoxOk 6 ⟨3157, 3173, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_224 :
    b6r4c_00b_evBoxOk 6 ⟨3173, 3189, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_225 :
    b6r4c_00b_evBoxOk 6 ⟨3189, 3205, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_226 :
    b6r4c_00b_evBoxOk 6 ⟨3205, 3221, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_227 :
    b6r4c_00b_evBoxOk 6 ⟨3221, 3253, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_228 :
    b6r4c_00b_evBoxOk 6 ⟨3253, 3285, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_229 :
    b6r4c_00b_evBoxOk 6 ⟨3285, 3317, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_230 :
    b6r4c_00b_evBoxOk 6 ⟨3317, 3349, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_231 :
    b6r4c_00b_evBoxOk 6 ⟨3349, 3381, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_232 :
    b6r4c_00b_evBoxOk 6 ⟨3381, 3413, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_233 :
    b6r4c_00b_evBoxOk 6 ⟨3413, 3445, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_234 :
    b6r4c_00b_evBoxOk 6 ⟨3445, 3477, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_235 :
    b6r4c_00b_evBoxOk 6 ⟨3477, 3509, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_236 :
    b6r4c_00b_evBoxOk 6 ⟨3509, 3541, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_237 :
    b6r4c_00b_evBoxOk 6 ⟨3541, 3573, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_238 :
    b6r4c_00b_evBoxOk 6 ⟨3573, 3605, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_239 :
    b6r4c_00b_evBoxOk 6 ⟨3605, 3637, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_240 :
    b6r4c_00b_evBoxOk 6 ⟨3637, 3669, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_241 :
    b6r4c_00b_evBoxOk 6 ⟨3669, 3701, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_242 :
    b6r4c_00b_evBoxOk 6 ⟨3701, 3733, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_243 :
    b6r4c_00b_evBoxOk 6 ⟨3733, 3765, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_244 :
    b6r4c_00b_evBoxOk 6 ⟨3765, 3797, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_245 :
    b6r4c_00b_evBoxOk 6 ⟨3797, 3829, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_246 :
    b6r4c_00b_evBoxOk 6 ⟨3829, 3861, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_247 :
    b6r4c_00b_evBoxOk 6 ⟨3861, 3893, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_248 :
    b6r4c_00b_evBoxOk 6 ⟨3893, 3925, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_249 :
    b6r4c_00b_evBoxOk 6 ⟨3925, 3957, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_250 :
    b6r4c_00b_evBoxOk 6 ⟨3957, 3989, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_251 :
    b6r4c_00b_evBoxOk 6 ⟨3989, 4021, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_252 :
    b6r4c_00b_evBoxOk 6 ⟨4021, 4053, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_253 :
    b6r4c_00b_evBoxOk 6 ⟨4053, 4085, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_254 :
    b6r4c_00b_evBoxOk 6 ⟨4085, 4149, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_255 :
    b6r4c_00b_evBoxOk 6 ⟨4149, 4213, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_256 :
    b6r4c_00b_evBoxOk 6 ⟨4213, 4277, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_257 :
    b6r4c_00b_evBoxOk 6 ⟨4277, 4341, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_258 :
    b6r4c_00b_evBoxOk 6 ⟨4341, 4405, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_259 :
    b6r4c_00b_evBoxOk 6 ⟨4405, 4469, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_260 :
    b6r4c_00b_evBoxOk 6 ⟨4469, 4533, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_261 :
    b6r4c_00b_evBoxOk 6 ⟨4533, 4597, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_262 :
    b6r4c_00b_evBoxOk 6 ⟨4597, 4661, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_263 :
    b6r4c_00b_evBoxOk 6 ⟨4661, 4725, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_264 :
    b6r4c_00b_evBoxOk 6 ⟨4725, 4789, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_265 :
    b6r4c_00b_evBoxOk 6 ⟨4789, 4853, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_266 :
    b6r4c_00b_evBoxOk 6 ⟨4853, 4917, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_267 :
    b6r4c_00b_evBoxOk 6 ⟨4917, 4981, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_268 :
    b6r4c_00b_evBoxOk 6 ⟨4981, 5045, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_269 :
    b6r4c_00b_evBoxOk 6 ⟨5045, 5109, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_270 :
    b6r4c_00b_evBoxOk 6 ⟨5109, 5173, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_271 :
    b6r4c_00b_evBoxOk 6 ⟨5173, 5237, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_272 :
    b6r4c_00b_evBoxOk 6 ⟨5237, 5301, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_273 :
    b6r4c_00b_evBoxOk 6 ⟨5301, 5429, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_274 :
    b6r4c_00b_evBoxOk 6 ⟨5429, 5557, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_275 :
    b6r4c_00b_evBoxOk 6 ⟨5557, 5685, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_276 :
    b6r4c_00b_evBoxOk 6 ⟨5685, 5813, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_277 :
    b6r4c_00b_evBoxOk 6 ⟨5813, 5941, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_278 :
    b6r4c_00b_evBoxOk 6 ⟨5941, 6069, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_279 :
    b6r4c_00b_evBoxOk 6 ⟨6069, 6197, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_280 :
    b6r4c_00b_evBoxOk 6 ⟨6197, 6325, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_281 :
    b6r4c_00b_evBoxOk 6 ⟨6325, 6453, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_282 :
    b6r4c_00b_evBoxOk 6 ⟨6453, 6581, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_283 :
    b6r4c_00b_evBoxOk 6 ⟨6581, 6709, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_284 :
    b6r4c_00b_evBoxOk 6 ⟨6709, 6837, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_285 :
    b6r4c_00b_evBoxOk 6 ⟨6837, 6965, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_286 :
    b6r4c_00b_evBoxOk 6 ⟨6965, 7093, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_287 :
    b6r4c_00b_evBoxOk 6 ⟨7093, 7221, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_288 :
    b6r4c_00b_evBoxOk 6 ⟨7221, 7349, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_289 :
    b6r4c_00b_evBoxOk 6 ⟨7349, 7477, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_290 :
    b6r4c_00b_evBoxOk 6 ⟨7477, 7605, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_291 :
    b6r4c_00b_evBoxOk 6 ⟨7605, 7861, 256, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_292 :
    b6r4c_00b_evBoxOk 6 ⟨7861, 8117, 256, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_293 :
    b6r4c_00b_evBoxOk 6 ⟨8117, 8373, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_294 :
    b6r4c_00b_evBoxOk 6 ⟨8373, 8629, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_295 :
    b6r4c_00b_evBoxOk 6 ⟨8629, 8885, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_296 :
    b6r4c_00b_evBoxOk 6 ⟨8885, 9141, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_297 :
    b6r4c_00b_evBoxOk 6 ⟨9141, 9397, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_298 :
    b6r4c_00b_evBoxOk 6 ⟨9397, 9653, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_299 :
    b6r4c_00b_evBoxOk 6 ⟨9653, 9909, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_300 :
    b6r4c_00b_evBoxOk 6 ⟨9909, 10165, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_301 :
    b6r4c_00b_evBoxOk 6 ⟨10165, 10421, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_302 :
    b6r4c_00b_evBoxOk 6 ⟨10421, 10677, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_303 :
    b6r4c_00b_evBoxOk 6 ⟨10677, 10933, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_304 :
    b6r4c_00b_evBoxOk 6 ⟨10933, 11189, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_305 :
    b6r4c_00b_evBoxOk 6 ⟨11189, 11445, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_306 :
    b6r4c_00b_evBoxOk 6 ⟨11445, 11701, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_307 :
    b6r4c_00b_evBoxOk 6 ⟨11701, 11957, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_308 :
    b6r4c_00b_evBoxOk 6 ⟨11957, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      2135 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      7 1 (b6r4c_00b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_59 <|
  hr
private theorem b6r4c_00b_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      2393 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      2135 256 (b6r4c_00b_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_119 <|
  hr
private theorem b6r4c_00b_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      2653 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      2393 256 (b6r4c_00b_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_179 <|
  hr
private theorem b6r4c_00b_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      3637 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      2653 256 (b6r4c_00b_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_239 <|
  hr
private theorem b6r4c_00b_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      9909 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      3637 256 (b6r4c_00b_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_299 <|
  hr
private theorem b6r4c_00b_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      9909 256 b6r4c_00b_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev6_308 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r4c_00b_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      6 48 1
      7 1 b6r4c_00b_ev6_boxes = true :=
  b6r4c_00b_ev6_ok_s0 <|
  b6r4c_00b_ev6_ok_s1 <|
  b6r4c_00b_ev6_ok_s2 <|
  b6r4c_00b_ev6_ok_s3 <|
  b6r4c_00b_ev6_ok_s4 <|
  b6r4c_00b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
