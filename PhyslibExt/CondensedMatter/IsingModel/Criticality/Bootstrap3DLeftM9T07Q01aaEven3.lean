/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q01aaCore

/-!
# Mixed Even Chunk 3 for `[0.515,0.51525]x[1.398,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t07q_01aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_01aa_ev6_0 :
    m9t07q_01aa_evBoxOk 6 ⟨1792, 1793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_1 :
    m9t07q_01aa_evBoxOk 6 ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_2 :
    m9t07q_01aa_evBoxOk 6 ⟨1795, 1797, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_3 :
    m9t07q_01aa_evBoxOk 6 ⟨1797, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_4 :
    m9t07q_01aa_evBoxOk 6 ⟨1799, 1801, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_5 :
    m9t07q_01aa_evBoxOk 6 ⟨1801, 1803, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_6 :
    m9t07q_01aa_evBoxOk 6 ⟨1803, 1805, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_7 :
    m9t07q_01aa_evBoxOk 6 ⟨1805, 1807, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_8 :
    m9t07q_01aa_evBoxOk 6 ⟨1807, 1811, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_9 :
    m9t07q_01aa_evBoxOk 6 ⟨1811, 1815, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_10 :
    m9t07q_01aa_evBoxOk 6 ⟨1815, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_11 :
    m9t07q_01aa_evBoxOk 6 ⟨1819, 1823, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_12 :
    m9t07q_01aa_evBoxOk 6 ⟨1823, 1827, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_13 :
    m9t07q_01aa_evBoxOk 6 ⟨1827, 1831, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_14 :
    m9t07q_01aa_evBoxOk 6 ⟨1831, 1835, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_15 :
    m9t07q_01aa_evBoxOk 6 ⟨1835, 1839, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_16 :
    m9t07q_01aa_evBoxOk 6 ⟨1839, 1843, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_17 :
    m9t07q_01aa_evBoxOk 6 ⟨1843, 1847, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_18 :
    m9t07q_01aa_evBoxOk 6 ⟨1847, 1851, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_19 :
    m9t07q_01aa_evBoxOk 6 ⟨1851, 1855, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_20 :
    m9t07q_01aa_evBoxOk 6 ⟨1855, 1859, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_21 :
    m9t07q_01aa_evBoxOk 6 ⟨1859, 1867, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_22 :
    m9t07q_01aa_evBoxOk 6 ⟨1867, 1875, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_23 :
    m9t07q_01aa_evBoxOk 6 ⟨1875, 1883, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_24 :
    m9t07q_01aa_evBoxOk 6 ⟨1883, 1891, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_25 :
    m9t07q_01aa_evBoxOk 6 ⟨1891, 1899, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_26 :
    m9t07q_01aa_evBoxOk 6 ⟨1899, 1907, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_27 :
    m9t07q_01aa_evBoxOk 6 ⟨1907, 1915, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_28 :
    m9t07q_01aa_evBoxOk 6 ⟨1915, 1923, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_29 :
    m9t07q_01aa_evBoxOk 6 ⟨1923, 1931, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_30 :
    m9t07q_01aa_evBoxOk 6 ⟨1931, 1939, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_31 :
    m9t07q_01aa_evBoxOk 6 ⟨1939, 1947, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_32 :
    m9t07q_01aa_evBoxOk 6 ⟨1947, 1955, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_33 :
    m9t07q_01aa_evBoxOk 6 ⟨1955, 1963, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_34 :
    m9t07q_01aa_evBoxOk 6 ⟨1963, 1971, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_35 :
    m9t07q_01aa_evBoxOk 6 ⟨1971, 1979, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_36 :
    m9t07q_01aa_evBoxOk 6 ⟨1979, 1987, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_37 :
    m9t07q_01aa_evBoxOk 6 ⟨1987, 1995, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_38 :
    m9t07q_01aa_evBoxOk 6 ⟨1995, 2003, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_39 :
    m9t07q_01aa_evBoxOk 6 ⟨2003, 2011, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_40 :
    m9t07q_01aa_evBoxOk 6 ⟨2011, 2019, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_41 :
    m9t07q_01aa_evBoxOk 6 ⟨2019, 2027, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_42 :
    m9t07q_01aa_evBoxOk 6 ⟨2027, 2035, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_43 :
    m9t07q_01aa_evBoxOk 6 ⟨2035, 2043, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_44 :
    m9t07q_01aa_evBoxOk 6 ⟨2043, 2051, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_45 :
    m9t07q_01aa_evBoxOk 6 ⟨2051, 2059, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_46 :
    m9t07q_01aa_evBoxOk 6 ⟨2059, 2067, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_47 :
    m9t07q_01aa_evBoxOk 6 ⟨2067, 2075, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_48 :
    m9t07q_01aa_evBoxOk 6 ⟨2075, 2083, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_49 :
    m9t07q_01aa_evBoxOk 6 ⟨2083, 2091, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_50 :
    m9t07q_01aa_evBoxOk 6 ⟨2091, 2099, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_51 :
    m9t07q_01aa_evBoxOk 6 ⟨2099, 2107, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_52 :
    m9t07q_01aa_evBoxOk 6 ⟨2107, 2115, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_53 :
    m9t07q_01aa_evBoxOk 6 ⟨2115, 2123, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_54 :
    m9t07q_01aa_evBoxOk 6 ⟨2123, 2131, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_55 :
    m9t07q_01aa_evBoxOk 6 ⟨2131, 2135, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_56 :
    m9t07q_01aa_evBoxOk 6 ⟨2135, 2139, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_57 :
    m9t07q_01aa_evBoxOk 6 ⟨2139, 2143, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_58 :
    m9t07q_01aa_evBoxOk 6 ⟨2143, 2147, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_59 :
    m9t07q_01aa_evBoxOk 6 ⟨2147, 2151, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_60 :
    m9t07q_01aa_evBoxOk 6 ⟨2151, 2155, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_61 :
    m9t07q_01aa_evBoxOk 6 ⟨2155, 2159, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_62 :
    m9t07q_01aa_evBoxOk 6 ⟨2159, 2163, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_63 :
    m9t07q_01aa_evBoxOk 6 ⟨2163, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_64 :
    m9t07q_01aa_evBoxOk 6 ⟨2167, 2171, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_65 :
    m9t07q_01aa_evBoxOk 6 ⟨2171, 2175, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_66 :
    m9t07q_01aa_evBoxOk 6 ⟨2175, 2179, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_67 :
    m9t07q_01aa_evBoxOk 6 ⟨2179, 2183, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_68 :
    m9t07q_01aa_evBoxOk 6 ⟨2183, 2187, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_69 :
    m9t07q_01aa_evBoxOk 6 ⟨2187, 2191, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_70 :
    m9t07q_01aa_evBoxOk 6 ⟨2191, 2195, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_71 :
    m9t07q_01aa_evBoxOk 6 ⟨2195, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_72 :
    m9t07q_01aa_evBoxOk 6 ⟨2199, 2203, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_73 :
    m9t07q_01aa_evBoxOk 6 ⟨2203, 2207, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_74 :
    m9t07q_01aa_evBoxOk 6 ⟨2207, 2211, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_75 :
    m9t07q_01aa_evBoxOk 6 ⟨2211, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_76 :
    m9t07q_01aa_evBoxOk 6 ⟨2215, 2219, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_77 :
    m9t07q_01aa_evBoxOk 6 ⟨2219, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_78 :
    m9t07q_01aa_evBoxOk 6 ⟨2223, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_79 :
    m9t07q_01aa_evBoxOk 6 ⟨2227, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_80 :
    m9t07q_01aa_evBoxOk 6 ⟨2231, 2235, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_81 :
    m9t07q_01aa_evBoxOk 6 ⟨2235, 2239, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_82 :
    m9t07q_01aa_evBoxOk 6 ⟨2239, 2243, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_83 :
    m9t07q_01aa_evBoxOk 6 ⟨2243, 2247, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_84 :
    m9t07q_01aa_evBoxOk 6 ⟨2247, 2251, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_85 :
    m9t07q_01aa_evBoxOk 6 ⟨2251, 2255, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_86 :
    m9t07q_01aa_evBoxOk 6 ⟨2255, 2259, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_87 :
    m9t07q_01aa_evBoxOk 6 ⟨2259, 2263, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_88 :
    m9t07q_01aa_evBoxOk 6 ⟨2263, 2267, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_89 :
    m9t07q_01aa_evBoxOk 6 ⟨2267, 2271, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_90 :
    m9t07q_01aa_evBoxOk 6 ⟨2271, 2275, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_91 :
    m9t07q_01aa_evBoxOk 6 ⟨2275, 2279, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_92 :
    m9t07q_01aa_evBoxOk 6 ⟨2279, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_93 :
    m9t07q_01aa_evBoxOk 6 ⟨2283, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_94 :
    m9t07q_01aa_evBoxOk 6 ⟨2287, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_95 :
    m9t07q_01aa_evBoxOk 6 ⟨2291, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_96 :
    m9t07q_01aa_evBoxOk 6 ⟨2295, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_97 :
    m9t07q_01aa_evBoxOk 6 ⟨2299, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_98 :
    m9t07q_01aa_evBoxOk 6 ⟨2303, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_99 :
    m9t07q_01aa_evBoxOk 6 ⟨2307, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_100 :
    m9t07q_01aa_evBoxOk 6 ⟨2311, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_101 :
    m9t07q_01aa_evBoxOk 6 ⟨2315, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_102 :
    m9t07q_01aa_evBoxOk 6 ⟨2319, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_103 :
    m9t07q_01aa_evBoxOk 6 ⟨2323, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_104 :
    m9t07q_01aa_evBoxOk 6 ⟨2327, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_105 :
    m9t07q_01aa_evBoxOk 6 ⟨2331, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_106 :
    m9t07q_01aa_evBoxOk 6 ⟨2335, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_107 :
    m9t07q_01aa_evBoxOk 6 ⟨2339, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_108 :
    m9t07q_01aa_evBoxOk 6 ⟨2343, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_109 :
    m9t07q_01aa_evBoxOk 6 ⟨2347, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_110 :
    m9t07q_01aa_evBoxOk 6 ⟨2351, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_111 :
    m9t07q_01aa_evBoxOk 6 ⟨2355, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_112 :
    m9t07q_01aa_evBoxOk 6 ⟨2359, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_113 :
    m9t07q_01aa_evBoxOk 6 ⟨2363, 2371, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_114 :
    m9t07q_01aa_evBoxOk 6 ⟨2371, 2379, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_115 :
    m9t07q_01aa_evBoxOk 6 ⟨2379, 2387, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_116 :
    m9t07q_01aa_evBoxOk 6 ⟨2387, 2395, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_117 :
    m9t07q_01aa_evBoxOk 6 ⟨2395, 2403, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_118 :
    m9t07q_01aa_evBoxOk 6 ⟨2403, 2411, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_119 :
    m9t07q_01aa_evBoxOk 6 ⟨2411, 2419, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_120 :
    m9t07q_01aa_evBoxOk 6 ⟨2419, 2427, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_121 :
    m9t07q_01aa_evBoxOk 6 ⟨2427, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_122 :
    m9t07q_01aa_evBoxOk 6 ⟨2435, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_123 :
    m9t07q_01aa_evBoxOk 6 ⟨2443, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_124 :
    m9t07q_01aa_evBoxOk 6 ⟨2451, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_125 :
    m9t07q_01aa_evBoxOk 6 ⟨2459, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_126 :
    m9t07q_01aa_evBoxOk 6 ⟨2467, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_127 :
    m9t07q_01aa_evBoxOk 6 ⟨2475, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_128 :
    m9t07q_01aa_evBoxOk 6 ⟨2483, 2491, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_129 :
    m9t07q_01aa_evBoxOk 6 ⟨2491, 2499, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_130 :
    m9t07q_01aa_evBoxOk 6 ⟨2499, 2507, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_131 :
    m9t07q_01aa_evBoxOk 6 ⟨2507, 2515, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_132 :
    m9t07q_01aa_evBoxOk 6 ⟨2515, 2523, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_133 :
    m9t07q_01aa_evBoxOk 6 ⟨2523, 2531, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_134 :
    m9t07q_01aa_evBoxOk 6 ⟨2531, 2539, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_135 :
    m9t07q_01aa_evBoxOk 6 ⟨2539, 2547, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_136 :
    m9t07q_01aa_evBoxOk 6 ⟨2547, 2555, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_137 :
    m9t07q_01aa_evBoxOk 6 ⟨2555, 2563, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_138 :
    m9t07q_01aa_evBoxOk 6 ⟨2563, 2571, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_139 :
    m9t07q_01aa_evBoxOk 6 ⟨2571, 2579, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_140 :
    m9t07q_01aa_evBoxOk 6 ⟨2579, 2587, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_141 :
    m9t07q_01aa_evBoxOk 6 ⟨2587, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_142 :
    m9t07q_01aa_evBoxOk 6 ⟨2591, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_143 :
    m9t07q_01aa_evBoxOk 6 ⟨2595, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_144 :
    m9t07q_01aa_evBoxOk 6 ⟨2599, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_145 :
    m9t07q_01aa_evBoxOk 6 ⟨2603, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_146 :
    m9t07q_01aa_evBoxOk 6 ⟨2607, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_147 :
    m9t07q_01aa_evBoxOk 6 ⟨2611, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_148 :
    m9t07q_01aa_evBoxOk 6 ⟨2615, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_149 :
    m9t07q_01aa_evBoxOk 6 ⟨2619, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_150 :
    m9t07q_01aa_evBoxOk 6 ⟨2623, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_151 :
    m9t07q_01aa_evBoxOk 6 ⟨2627, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_152 :
    m9t07q_01aa_evBoxOk 6 ⟨2631, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_153 :
    m9t07q_01aa_evBoxOk 6 ⟨2635, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_154 :
    m9t07q_01aa_evBoxOk 6 ⟨2639, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_155 :
    m9t07q_01aa_evBoxOk 6 ⟨2643, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_156 :
    m9t07q_01aa_evBoxOk 6 ⟨2647, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_157 :
    m9t07q_01aa_evBoxOk 6 ⟨2651, 2655, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_158 :
    m9t07q_01aa_evBoxOk 6 ⟨2655, 2659, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_159 :
    m9t07q_01aa_evBoxOk 6 ⟨2659, 2663, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_160 :
    m9t07q_01aa_evBoxOk 6 ⟨2663, 2667, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_161 :
    m9t07q_01aa_evBoxOk 6 ⟨2667, 2671, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_162 :
    m9t07q_01aa_evBoxOk 6 ⟨2671, 2675, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_163 :
    m9t07q_01aa_evBoxOk 6 ⟨2675, 2679, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_164 :
    m9t07q_01aa_evBoxOk 6 ⟨2679, 2683, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_165 :
    m9t07q_01aa_evBoxOk 6 ⟨2683, 2687, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_166 :
    m9t07q_01aa_evBoxOk 6 ⟨2687, 2691, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_167 :
    m9t07q_01aa_evBoxOk 6 ⟨2691, 2695, 256, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_168 :
    m9t07q_01aa_evBoxOk 6 ⟨2695, 2697, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_169 :
    m9t07q_01aa_evBoxOk 6 ⟨2697, 2699, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_170 :
    m9t07q_01aa_evBoxOk 6 ⟨2699, 2701, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_171 :
    m9t07q_01aa_evBoxOk 6 ⟨2701, 2703, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_172 :
    m9t07q_01aa_evBoxOk 6 ⟨2703, 2705, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_173 :
    m9t07q_01aa_evBoxOk 6 ⟨2705, 2707, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_174 :
    m9t07q_01aa_evBoxOk 6 ⟨2707, 2709, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_175 :
    m9t07q_01aa_evBoxOk 6 ⟨2709, 2711, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_176 :
    m9t07q_01aa_evBoxOk 6 ⟨2711, 2713, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_177 :
    m9t07q_01aa_evBoxOk 6 ⟨2713, 2715, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_178 :
    m9t07q_01aa_evBoxOk 6 ⟨2715, 2717, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_179 :
    m9t07q_01aa_evBoxOk 6 ⟨2717, 2719, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_180 :
    m9t07q_01aa_evBoxOk 6 ⟨2719, 2721, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_181 :
    m9t07q_01aa_evBoxOk 6 ⟨2721, 2723, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_182 :
    m9t07q_01aa_evBoxOk 6 ⟨2723, 2725, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_183 :
    m9t07q_01aa_evBoxOk 6 ⟨2725, 2727, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_184 :
    m9t07q_01aa_evBoxOk 6 ⟨2727, 2729, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_185 :
    m9t07q_01aa_evBoxOk 6 ⟨2729, 2731, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_186 :
    m9t07q_01aa_evBoxOk 6 ⟨2731, 2733, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_187 :
    m9t07q_01aa_evBoxOk 6 ⟨2733, 2735, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_188 :
    m9t07q_01aa_evBoxOk 6 ⟨2735, 2737, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_189 :
    m9t07q_01aa_evBoxOk 6 ⟨2737, 2739, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_190 :
    m9t07q_01aa_evBoxOk 6 ⟨2739, 2741, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_191 :
    m9t07q_01aa_evBoxOk 6 ⟨2741, 2743, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_192 :
    m9t07q_01aa_evBoxOk 6 ⟨2743, 2745, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_193 :
    m9t07q_01aa_evBoxOk 6 ⟨2745, 2747, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_194 :
    m9t07q_01aa_evBoxOk 6 ⟨2747, 2749, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_195 :
    m9t07q_01aa_evBoxOk 6 ⟨2749, 2751, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_196 :
    m9t07q_01aa_evBoxOk 6 ⟨2751, 2753, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_197 :
    m9t07q_01aa_evBoxOk 6 ⟨2753, 2755, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_198 :
    m9t07q_01aa_evBoxOk 6 ⟨2755, 2757, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_199 :
    m9t07q_01aa_evBoxOk 6 ⟨2757, 2759, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_200 :
    m9t07q_01aa_evBoxOk 6 ⟨2759, 2761, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_201 :
    m9t07q_01aa_evBoxOk 6 ⟨2761, 2763, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_202 :
    m9t07q_01aa_evBoxOk 6 ⟨2763, 2765, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_203 :
    m9t07q_01aa_evBoxOk 6 ⟨2765, 2767, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_204 :
    m9t07q_01aa_evBoxOk 6 ⟨2767, 2769, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_205 :
    m9t07q_01aa_evBoxOk 6 ⟨2769, 2771, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_206 :
    m9t07q_01aa_evBoxOk 6 ⟨2771, 2773, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_207 :
    m9t07q_01aa_evBoxOk 6 ⟨2773, 2775, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_208 :
    m9t07q_01aa_evBoxOk 6 ⟨2775, 2777, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_209 :
    m9t07q_01aa_evBoxOk 6 ⟨2777, 2779, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_210 :
    m9t07q_01aa_evBoxOk 6 ⟨2779, 2781, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_211 :
    m9t07q_01aa_evBoxOk 6 ⟨2781, 2783, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_212 :
    m9t07q_01aa_evBoxOk 6 ⟨2783, 2785, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_213 :
    m9t07q_01aa_evBoxOk 6 ⟨2785, 2787, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_214 :
    m9t07q_01aa_evBoxOk 6 ⟨2787, 2789, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_215 :
    m9t07q_01aa_evBoxOk 6 ⟨2789, 2791, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_216 :
    m9t07q_01aa_evBoxOk 6 ⟨2791, 2793, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_217 :
    m9t07q_01aa_evBoxOk 6 ⟨2793, 2795, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_218 :
    m9t07q_01aa_evBoxOk 6 ⟨2795, 2797, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_219 :
    m9t07q_01aa_evBoxOk 6 ⟨2797, 2799, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_220 :
    m9t07q_01aa_evBoxOk 6 ⟨2799, 2801, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_221 :
    m9t07q_01aa_evBoxOk 6 ⟨2801, 2803, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_222 :
    m9t07q_01aa_evBoxOk 6 ⟨2803, 2805, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_223 :
    m9t07q_01aa_evBoxOk 6 ⟨2805, 2809, 256, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_224 :
    m9t07q_01aa_evBoxOk 6 ⟨2809, 2813, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_225 :
    m9t07q_01aa_evBoxOk 6 ⟨2813, 2817, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_226 :
    m9t07q_01aa_evBoxOk 6 ⟨2817, 2821, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_227 :
    m9t07q_01aa_evBoxOk 6 ⟨2821, 2825, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_228 :
    m9t07q_01aa_evBoxOk 6 ⟨2825, 2829, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_229 :
    m9t07q_01aa_evBoxOk 6 ⟨2829, 2833, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_230 :
    m9t07q_01aa_evBoxOk 6 ⟨2833, 2837, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_231 :
    m9t07q_01aa_evBoxOk 6 ⟨2837, 2841, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_232 :
    m9t07q_01aa_evBoxOk 6 ⟨2841, 2845, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_233 :
    m9t07q_01aa_evBoxOk 6 ⟨2845, 2849, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_234 :
    m9t07q_01aa_evBoxOk 6 ⟨2849, 2853, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_235 :
    m9t07q_01aa_evBoxOk 6 ⟨2853, 2857, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_236 :
    m9t07q_01aa_evBoxOk 6 ⟨2857, 2861, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_237 :
    m9t07q_01aa_evBoxOk 6 ⟨2861, 2865, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_238 :
    m9t07q_01aa_evBoxOk 6 ⟨2865, 2869, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_239 :
    m9t07q_01aa_evBoxOk 6 ⟨2869, 2873, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_240 :
    m9t07q_01aa_evBoxOk 6 ⟨2873, 2877, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_241 :
    m9t07q_01aa_evBoxOk 6 ⟨2877, 2881, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_242 :
    m9t07q_01aa_evBoxOk 6 ⟨2881, 2885, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_243 :
    m9t07q_01aa_evBoxOk 6 ⟨2885, 2889, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_244 :
    m9t07q_01aa_evBoxOk 6 ⟨2889, 2893, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_245 :
    m9t07q_01aa_evBoxOk 6 ⟨2893, 2897, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_246 :
    m9t07q_01aa_evBoxOk 6 ⟨2897, 2901, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_247 :
    m9t07q_01aa_evBoxOk 6 ⟨2901, 2905, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_248 :
    m9t07q_01aa_evBoxOk 6 ⟨2905, 2909, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_249 :
    m9t07q_01aa_evBoxOk 6 ⟨2909, 2913, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_250 :
    m9t07q_01aa_evBoxOk 6 ⟨2913, 2917, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_251 :
    m9t07q_01aa_evBoxOk 6 ⟨2917, 2921, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_252 :
    m9t07q_01aa_evBoxOk 6 ⟨2921, 2925, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_253 :
    m9t07q_01aa_evBoxOk 6 ⟨2925, 2933, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_254 :
    m9t07q_01aa_evBoxOk 6 ⟨2933, 2941, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_255 :
    m9t07q_01aa_evBoxOk 6 ⟨2941, 2949, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_256 :
    m9t07q_01aa_evBoxOk 6 ⟨2949, 2957, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_257 :
    m9t07q_01aa_evBoxOk 6 ⟨2957, 2965, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_258 :
    m9t07q_01aa_evBoxOk 6 ⟨2965, 2973, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_259 :
    m9t07q_01aa_evBoxOk 6 ⟨2973, 2981, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_260 :
    m9t07q_01aa_evBoxOk 6 ⟨2981, 2989, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_261 :
    m9t07q_01aa_evBoxOk 6 ⟨2989, 2997, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_262 :
    m9t07q_01aa_evBoxOk 6 ⟨2997, 3005, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_263 :
    m9t07q_01aa_evBoxOk 6 ⟨3005, 3013, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_264 :
    m9t07q_01aa_evBoxOk 6 ⟨3013, 3021, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_265 :
    m9t07q_01aa_evBoxOk 6 ⟨3021, 3029, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_266 :
    m9t07q_01aa_evBoxOk 6 ⟨3029, 3037, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_267 :
    m9t07q_01aa_evBoxOk 6 ⟨3037, 3045, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_268 :
    m9t07q_01aa_evBoxOk 6 ⟨3045, 3053, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_269 :
    m9t07q_01aa_evBoxOk 6 ⟨3053, 3061, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_270 :
    m9t07q_01aa_evBoxOk 6 ⟨3061, 3069, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_271 :
    m9t07q_01aa_evBoxOk 6 ⟨3069, 3077, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_272 :
    m9t07q_01aa_evBoxOk 6 ⟨3077, 3085, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_273 :
    m9t07q_01aa_evBoxOk 6 ⟨3085, 3093, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_274 :
    m9t07q_01aa_evBoxOk 6 ⟨3093, 3101, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_275 :
    m9t07q_01aa_evBoxOk 6 ⟨3101, 3109, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_276 :
    m9t07q_01aa_evBoxOk 6 ⟨3109, 3117, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_277 :
    m9t07q_01aa_evBoxOk 6 ⟨3117, 3125, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_278 :
    m9t07q_01aa_evBoxOk 6 ⟨3125, 3133, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_279 :
    m9t07q_01aa_evBoxOk 6 ⟨3133, 3141, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_280 :
    m9t07q_01aa_evBoxOk 6 ⟨3141, 3149, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_281 :
    m9t07q_01aa_evBoxOk 6 ⟨3149, 3157, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_282 :
    m9t07q_01aa_evBoxOk 6 ⟨3157, 3165, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_283 :
    m9t07q_01aa_evBoxOk 6 ⟨3165, 3181, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_284 :
    m9t07q_01aa_evBoxOk 6 ⟨3181, 3197, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_285 :
    m9t07q_01aa_evBoxOk 6 ⟨3197, 3213, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_286 :
    m9t07q_01aa_evBoxOk 6 ⟨3213, 3229, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_287 :
    m9t07q_01aa_evBoxOk 6 ⟨3229, 3245, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_288 :
    m9t07q_01aa_evBoxOk 6 ⟨3245, 3261, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_289 :
    m9t07q_01aa_evBoxOk 6 ⟨3261, 3277, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_290 :
    m9t07q_01aa_evBoxOk 6 ⟨3277, 3293, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_291 :
    m9t07q_01aa_evBoxOk 6 ⟨3293, 3309, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_292 :
    m9t07q_01aa_evBoxOk 6 ⟨3309, 3325, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_293 :
    m9t07q_01aa_evBoxOk 6 ⟨3325, 3341, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_294 :
    m9t07q_01aa_evBoxOk 6 ⟨3341, 3357, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_295 :
    m9t07q_01aa_evBoxOk 6 ⟨3357, 3373, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_296 :
    m9t07q_01aa_evBoxOk 6 ⟨3373, 3389, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_297 :
    m9t07q_01aa_evBoxOk 6 ⟨3389, 3405, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_298 :
    m9t07q_01aa_evBoxOk 6 ⟨3405, 3421, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_299 :
    m9t07q_01aa_evBoxOk 6 ⟨3421, 3437, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_300 :
    m9t07q_01aa_evBoxOk 6 ⟨3437, 3453, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_301 :
    m9t07q_01aa_evBoxOk 6 ⟨3453, 3469, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_302 :
    m9t07q_01aa_evBoxOk 6 ⟨3469, 3485, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_303 :
    m9t07q_01aa_evBoxOk 6 ⟨3485, 3501, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_304 :
    m9t07q_01aa_evBoxOk 6 ⟨3501, 3517, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_305 :
    m9t07q_01aa_evBoxOk 6 ⟨3517, 3549, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_306 :
    m9t07q_01aa_evBoxOk 6 ⟨3549, 3581, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_307 :
    m9t07q_01aa_evBoxOk 6 ⟨3581, 3613, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_308 :
    m9t07q_01aa_evBoxOk 6 ⟨3613, 3645, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_309 :
    m9t07q_01aa_evBoxOk 6 ⟨3645, 3677, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_310 :
    m9t07q_01aa_evBoxOk 6 ⟨3677, 3709, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_311 :
    m9t07q_01aa_evBoxOk 6 ⟨3709, 3741, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_312 :
    m9t07q_01aa_evBoxOk 6 ⟨3741, 3773, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_313 :
    m9t07q_01aa_evBoxOk 6 ⟨3773, 3805, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_314 :
    m9t07q_01aa_evBoxOk 6 ⟨3805, 3837, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_315 :
    m9t07q_01aa_evBoxOk 6 ⟨3837, 3869, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_316 :
    m9t07q_01aa_evBoxOk 6 ⟨3869, 3901, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_317 :
    m9t07q_01aa_evBoxOk 6 ⟨3901, 3933, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_318 :
    m9t07q_01aa_evBoxOk 6 ⟨3933, 3965, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_319 :
    m9t07q_01aa_evBoxOk 6 ⟨3965, 3997, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_320 :
    m9t07q_01aa_evBoxOk 6 ⟨3997, 4029, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_321 :
    m9t07q_01aa_evBoxOk 6 ⟨4029, 4061, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_322 :
    m9t07q_01aa_evBoxOk 6 ⟨4061, 4093, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_323 :
    m9t07q_01aa_evBoxOk 6 ⟨4093, 4157, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_324 :
    m9t07q_01aa_evBoxOk 6 ⟨4157, 4221, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_325 :
    m9t07q_01aa_evBoxOk 6 ⟨4221, 4285, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_326 :
    m9t07q_01aa_evBoxOk 6 ⟨4285, 4349, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_327 :
    m9t07q_01aa_evBoxOk 6 ⟨4349, 4413, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_328 :
    m9t07q_01aa_evBoxOk 6 ⟨4413, 4477, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_329 :
    m9t07q_01aa_evBoxOk 6 ⟨4477, 4541, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_330 :
    m9t07q_01aa_evBoxOk 6 ⟨4541, 4605, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_331 :
    m9t07q_01aa_evBoxOk 6 ⟨4605, 4669, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_332 :
    m9t07q_01aa_evBoxOk 6 ⟨4669, 4733, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_333 :
    m9t07q_01aa_evBoxOk 6 ⟨4733, 4797, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_334 :
    m9t07q_01aa_evBoxOk 6 ⟨4797, 4861, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_335 :
    m9t07q_01aa_evBoxOk 6 ⟨4861, 4925, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_336 :
    m9t07q_01aa_evBoxOk 6 ⟨4925, 4989, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_337 :
    m9t07q_01aa_evBoxOk 6 ⟨4989, 5117, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_338 :
    m9t07q_01aa_evBoxOk 6 ⟨5117, 5245, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_339 :
    m9t07q_01aa_evBoxOk 6 ⟨5245, 5373, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_340 :
    m9t07q_01aa_evBoxOk 6 ⟨5373, 5501, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_341 :
    m9t07q_01aa_evBoxOk 6 ⟨5501, 5629, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_342 :
    m9t07q_01aa_evBoxOk 6 ⟨5629, 5757, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_343 :
    m9t07q_01aa_evBoxOk 6 ⟨5757, 5885, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_344 :
    m9t07q_01aa_evBoxOk 6 ⟨5885, 6013, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_345 :
    m9t07q_01aa_evBoxOk 6 ⟨6013, 6141, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_346 :
    m9t07q_01aa_evBoxOk 6 ⟨6141, 6269, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_347 :
    m9t07q_01aa_evBoxOk 6 ⟨6269, 6397, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_348 :
    m9t07q_01aa_evBoxOk 6 ⟨6397, 6525, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_349 :
    m9t07q_01aa_evBoxOk 6 ⟨6525, 6653, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_350 :
    m9t07q_01aa_evBoxOk 6 ⟨6653, 6909, 256, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_351 :
    m9t07q_01aa_evBoxOk 6 ⟨6909, 7165, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_352 :
    m9t07q_01aa_evBoxOk 6 ⟨7165, 7421, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_353 :
    m9t07q_01aa_evBoxOk 6 ⟨7421, 7677, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_354 :
    m9t07q_01aa_evBoxOk 6 ⟨7677, 7933, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_355 :
    m9t07q_01aa_evBoxOk 6 ⟨7933, 8189, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_356 :
    m9t07q_01aa_evBoxOk 6 ⟨8189, 8445, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_357 :
    m9t07q_01aa_evBoxOk 6 ⟨8445, 8701, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_358 :
    m9t07q_01aa_evBoxOk 6 ⟨8701, 8957, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_359 :
    m9t07q_01aa_evBoxOk 6 ⟨8957, 9213, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_360 :
    m9t07q_01aa_evBoxOk 6 ⟨9213, 9469, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_361 :
    m9t07q_01aa_evBoxOk 6 ⟨9469, 9725, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_362 :
    m9t07q_01aa_evBoxOk 6 ⟨9725, 9981, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_363 :
    m9t07q_01aa_evBoxOk 6 ⟨9981, 10237, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_364 :
    m9t07q_01aa_evBoxOk 6 ⟨10237, 10493, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_365 :
    m9t07q_01aa_evBoxOk 6 ⟨10493, 10749, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_366 :
    m9t07q_01aa_evBoxOk 6 ⟨10749, 11261, 256, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_367 :
    m9t07q_01aa_evBoxOk 6 ⟨11261, 11773, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_368 :
    m9t07q_01aa_evBoxOk 6 ⟨11773, 12288, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_01aa_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      2151 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      7 1 (m9t07q_01aa_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_59 <|
  hr
private theorem m9t07q_01aa_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      2419 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      2151 256 (m9t07q_01aa_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_119 <|
  hr
private theorem m9t07q_01aa_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      2719 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      2419 256 (m9t07q_01aa_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_179 <|
  hr
private theorem m9t07q_01aa_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      2873 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      2719 256 (m9t07q_01aa_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_239 <|
  hr
private theorem m9t07q_01aa_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      3437 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      2873 256 (m9t07q_01aa_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_299 <|
  hr
private theorem m9t07q_01aa_ev6_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      9213 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      3437 256 (m9t07q_01aa_ev6_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_359 <|
  hr
private theorem m9t07q_01aa_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      9213 256 m9t07q_01aa_ev6_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_01aa_ev6_368 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07q_01aa_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_01aa_m11 m9t07q_01aa_m12 m9t07q_01aa_m22
      m9t07q_01aa_m11Col m9t07q_01aa_m12Col m9t07q_01aa_m22Col
      m9t07q_01aa_hsI m9t07q_01aa_hσI m9t07q_01aa_heI
      6 48 1
      7 1 m9t07q_01aa_ev6_boxes = true :=
  m9t07q_01aa_ev6_ok_s0 <|
  m9t07q_01aa_ev6_ok_s1 <|
  m9t07q_01aa_ev6_ok_s2 <|
  m9t07q_01aa_ev6_ok_s3 <|
  m9t07q_01aa_ev6_ok_s4 <|
  m9t07q_01aa_ev6_ok_s5 <|
  m9t07q_01aa_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
