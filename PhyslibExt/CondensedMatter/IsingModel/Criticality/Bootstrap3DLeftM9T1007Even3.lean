/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1007Core

/-!
# Mixed Even Chunk 3 for `[0.516,0.517]x[1.4035,1.404]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t10_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_07_ev6_0 :
    m9t10_07_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_1 :
    m9t10_07_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_2 :
    m9t10_07_evBoxOk 6 ⟨1795, 1799, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_3 :
    m9t10_07_evBoxOk 6 ⟨1799, 1803, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_4 :
    m9t10_07_evBoxOk 6 ⟨1803, 1807, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_5 :
    m9t10_07_evBoxOk 6 ⟨1807, 1811, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_6 :
    m9t10_07_evBoxOk 6 ⟨1811, 1819, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_7 :
    m9t10_07_evBoxOk 6 ⟨1819, 1827, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_8 :
    m9t10_07_evBoxOk 6 ⟨1827, 1835, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_9 :
    m9t10_07_evBoxOk 6 ⟨1835, 1843, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_10 :
    m9t10_07_evBoxOk 6 ⟨1843, 1851, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_11 :
    m9t10_07_evBoxOk 6 ⟨1851, 1859, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_12 :
    m9t10_07_evBoxOk 6 ⟨1859, 1867, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_13 :
    m9t10_07_evBoxOk 6 ⟨1867, 1875, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_14 :
    m9t10_07_evBoxOk 6 ⟨1875, 1883, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_15 :
    m9t10_07_evBoxOk 6 ⟨1883, 1891, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_16 :
    m9t10_07_evBoxOk 6 ⟨1891, 1899, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_17 :
    m9t10_07_evBoxOk 6 ⟨1899, 1907, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_18 :
    m9t10_07_evBoxOk 6 ⟨1907, 1911, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_19 :
    m9t10_07_evBoxOk 6 ⟨1911, 1915, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_20 :
    m9t10_07_evBoxOk 6 ⟨1915, 1919, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_21 :
    m9t10_07_evBoxOk 6 ⟨1919, 1923, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_22 :
    m9t10_07_evBoxOk 6 ⟨1923, 1927, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_23 :
    m9t10_07_evBoxOk 6 ⟨1927, 1931, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_24 :
    m9t10_07_evBoxOk 6 ⟨1931, 1935, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_25 :
    m9t10_07_evBoxOk 6 ⟨1935, 1939, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_26 :
    m9t10_07_evBoxOk 6 ⟨1939, 1943, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_27 :
    m9t10_07_evBoxOk 6 ⟨1943, 1947, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_28 :
    m9t10_07_evBoxOk 6 ⟨1947, 1951, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_29 :
    m9t10_07_evBoxOk 6 ⟨1951, 1955, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_30 :
    m9t10_07_evBoxOk 6 ⟨1955, 1959, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_31 :
    m9t10_07_evBoxOk 6 ⟨1959, 1963, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_32 :
    m9t10_07_evBoxOk 6 ⟨1963, 1967, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_33 :
    m9t10_07_evBoxOk 6 ⟨1967, 1971, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_34 :
    m9t10_07_evBoxOk 6 ⟨1971, 1975, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_35 :
    m9t10_07_evBoxOk 6 ⟨1975, 1979, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_36 :
    m9t10_07_evBoxOk 6 ⟨1979, 1983, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_37 :
    m9t10_07_evBoxOk 6 ⟨1983, 1987, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_38 :
    m9t10_07_evBoxOk 6 ⟨1987, 1991, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_39 :
    m9t10_07_evBoxOk 6 ⟨1991, 1995, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_40 :
    m9t10_07_evBoxOk 6 ⟨1995, 1999, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_41 :
    m9t10_07_evBoxOk 6 ⟨1999, 2003, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_42 :
    m9t10_07_evBoxOk 6 ⟨2003, 2007, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_43 :
    m9t10_07_evBoxOk 6 ⟨2007, 2011, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_44 :
    m9t10_07_evBoxOk 6 ⟨2011, 2019, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_45 :
    m9t10_07_evBoxOk 6 ⟨2019, 2027, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_46 :
    m9t10_07_evBoxOk 6 ⟨2027, 2035, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_47 :
    m9t10_07_evBoxOk 6 ⟨2035, 2043, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_48 :
    m9t10_07_evBoxOk 6 ⟨2043, 2051, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_49 :
    m9t10_07_evBoxOk 6 ⟨2051, 2059, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_50 :
    m9t10_07_evBoxOk 6 ⟨2059, 2067, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_51 :
    m9t10_07_evBoxOk 6 ⟨2067, 2075, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_52 :
    m9t10_07_evBoxOk 6 ⟨2075, 2083, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_53 :
    m9t10_07_evBoxOk 6 ⟨2083, 2091, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_54 :
    m9t10_07_evBoxOk 6 ⟨2091, 2099, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_55 :
    m9t10_07_evBoxOk 6 ⟨2099, 2107, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_56 :
    m9t10_07_evBoxOk 6 ⟨2107, 2115, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_57 :
    m9t10_07_evBoxOk 6 ⟨2115, 2123, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_58 :
    m9t10_07_evBoxOk 6 ⟨2123, 2131, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_59 :
    m9t10_07_evBoxOk 6 ⟨2131, 2139, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_60 :
    m9t10_07_evBoxOk 6 ⟨2139, 2147, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_61 :
    m9t10_07_evBoxOk 6 ⟨2147, 2155, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_62 :
    m9t10_07_evBoxOk 6 ⟨2155, 2163, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_63 :
    m9t10_07_evBoxOk 6 ⟨2163, 2171, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_64 :
    m9t10_07_evBoxOk 6 ⟨2171, 2179, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_65 :
    m9t10_07_evBoxOk 6 ⟨2179, 2187, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_66 :
    m9t10_07_evBoxOk 6 ⟨2187, 2195, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_67 :
    m9t10_07_evBoxOk 6 ⟨2195, 2203, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_68 :
    m9t10_07_evBoxOk 6 ⟨2203, 2211, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_69 :
    m9t10_07_evBoxOk 6 ⟨2211, 2219, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_70 :
    m9t10_07_evBoxOk 6 ⟨2219, 2227, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_71 :
    m9t10_07_evBoxOk 6 ⟨2227, 2235, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_72 :
    m9t10_07_evBoxOk 6 ⟨2235, 2243, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_73 :
    m9t10_07_evBoxOk 6 ⟨2243, 2251, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_74 :
    m9t10_07_evBoxOk 6 ⟨2251, 2259, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_75 :
    m9t10_07_evBoxOk 6 ⟨2259, 2267, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_76 :
    m9t10_07_evBoxOk 6 ⟨2267, 2275, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_77 :
    m9t10_07_evBoxOk 6 ⟨2275, 2283, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_78 :
    m9t10_07_evBoxOk 6 ⟨2283, 2291, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_79 :
    m9t10_07_evBoxOk 6 ⟨2291, 2299, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_80 :
    m9t10_07_evBoxOk 6 ⟨2299, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_81 :
    m9t10_07_evBoxOk 6 ⟨2307, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_82 :
    m9t10_07_evBoxOk 6 ⟨2315, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_83 :
    m9t10_07_evBoxOk 6 ⟨2323, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_84 :
    m9t10_07_evBoxOk 6 ⟨2331, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_85 :
    m9t10_07_evBoxOk 6 ⟨2339, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_86 :
    m9t10_07_evBoxOk 6 ⟨2347, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_87 :
    m9t10_07_evBoxOk 6 ⟨2355, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_88 :
    m9t10_07_evBoxOk 6 ⟨2363, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_89 :
    m9t10_07_evBoxOk 6 ⟨2371, 2379, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_90 :
    m9t10_07_evBoxOk 6 ⟨2379, 2387, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_91 :
    m9t10_07_evBoxOk 6 ⟨2387, 2395, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_92 :
    m9t10_07_evBoxOk 6 ⟨2395, 2403, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_93 :
    m9t10_07_evBoxOk 6 ⟨2403, 2411, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_94 :
    m9t10_07_evBoxOk 6 ⟨2411, 2419, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_95 :
    m9t10_07_evBoxOk 6 ⟨2419, 2427, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_96 :
    m9t10_07_evBoxOk 6 ⟨2427, 2431, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_97 :
    m9t10_07_evBoxOk 6 ⟨2431, 2435, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_98 :
    m9t10_07_evBoxOk 6 ⟨2435, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_99 :
    m9t10_07_evBoxOk 6 ⟨2439, 2443, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_100 :
    m9t10_07_evBoxOk 6 ⟨2443, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_101 :
    m9t10_07_evBoxOk 6 ⟨2447, 2451, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_102 :
    m9t10_07_evBoxOk 6 ⟨2451, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_103 :
    m9t10_07_evBoxOk 6 ⟨2455, 2459, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_104 :
    m9t10_07_evBoxOk 6 ⟨2459, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_105 :
    m9t10_07_evBoxOk 6 ⟨2463, 2467, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_106 :
    m9t10_07_evBoxOk 6 ⟨2467, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_107 :
    m9t10_07_evBoxOk 6 ⟨2471, 2475, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_108 :
    m9t10_07_evBoxOk 6 ⟨2475, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_109 :
    m9t10_07_evBoxOk 6 ⟨2479, 2483, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_110 :
    m9t10_07_evBoxOk 6 ⟨2483, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_111 :
    m9t10_07_evBoxOk 6 ⟨2487, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_112 :
    m9t10_07_evBoxOk 6 ⟨2491, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_113 :
    m9t10_07_evBoxOk 6 ⟨2495, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_114 :
    m9t10_07_evBoxOk 6 ⟨2499, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_115 :
    m9t10_07_evBoxOk 6 ⟨2503, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_116 :
    m9t10_07_evBoxOk 6 ⟨2507, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_117 :
    m9t10_07_evBoxOk 6 ⟨2511, 2515, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_118 :
    m9t10_07_evBoxOk 6 ⟨2515, 2519, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_119 :
    m9t10_07_evBoxOk 6 ⟨2519, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_120 :
    m9t10_07_evBoxOk 6 ⟨2523, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_121 :
    m9t10_07_evBoxOk 6 ⟨2527, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_122 :
    m9t10_07_evBoxOk 6 ⟨2531, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_123 :
    m9t10_07_evBoxOk 6 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_124 :
    m9t10_07_evBoxOk 6 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_125 :
    m9t10_07_evBoxOk 6 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_126 :
    m9t10_07_evBoxOk 6 ⟨2547, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_127 :
    m9t10_07_evBoxOk 6 ⟨2551, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_128 :
    m9t10_07_evBoxOk 6 ⟨2555, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_129 :
    m9t10_07_evBoxOk 6 ⟨2559, 2563, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_130 :
    m9t10_07_evBoxOk 6 ⟨2563, 2567, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_131 :
    m9t10_07_evBoxOk 6 ⟨2567, 2571, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_132 :
    m9t10_07_evBoxOk 6 ⟨2571, 2575, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_133 :
    m9t10_07_evBoxOk 6 ⟨2575, 2579, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_134 :
    m9t10_07_evBoxOk 6 ⟨2579, 2583, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_135 :
    m9t10_07_evBoxOk 6 ⟨2583, 2587, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_136 :
    m9t10_07_evBoxOk 6 ⟨2587, 2591, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_137 :
    m9t10_07_evBoxOk 6 ⟨2591, 2595, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_138 :
    m9t10_07_evBoxOk 6 ⟨2595, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_139 :
    m9t10_07_evBoxOk 6 ⟨2599, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_140 :
    m9t10_07_evBoxOk 6 ⟨2603, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_141 :
    m9t10_07_evBoxOk 6 ⟨2607, 2611, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_142 :
    m9t10_07_evBoxOk 6 ⟨2611, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_143 :
    m9t10_07_evBoxOk 6 ⟨2615, 2619, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_144 :
    m9t10_07_evBoxOk 6 ⟨2619, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_145 :
    m9t10_07_evBoxOk 6 ⟨2623, 2627, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_146 :
    m9t10_07_evBoxOk 6 ⟨2627, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_147 :
    m9t10_07_evBoxOk 6 ⟨2631, 2635, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_148 :
    m9t10_07_evBoxOk 6 ⟨2635, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_149 :
    m9t10_07_evBoxOk 6 ⟨2639, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_150 :
    m9t10_07_evBoxOk 6 ⟨2643, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_151 :
    m9t10_07_evBoxOk 6 ⟨2647, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_152 :
    m9t10_07_evBoxOk 6 ⟨2651, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_153 :
    m9t10_07_evBoxOk 6 ⟨2655, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_154 :
    m9t10_07_evBoxOk 6 ⟨2659, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_155 :
    m9t10_07_evBoxOk 6 ⟨2663, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_156 :
    m9t10_07_evBoxOk 6 ⟨2667, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_157 :
    m9t10_07_evBoxOk 6 ⟨2671, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_158 :
    m9t10_07_evBoxOk 6 ⟨2675, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_159 :
    m9t10_07_evBoxOk 6 ⟨2679, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_160 :
    m9t10_07_evBoxOk 6 ⟨2683, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_161 :
    m9t10_07_evBoxOk 6 ⟨2687, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_162 :
    m9t10_07_evBoxOk 6 ⟨2691, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_163 :
    m9t10_07_evBoxOk 6 ⟨2695, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_164 :
    m9t10_07_evBoxOk 6 ⟨2699, 2707, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_165 :
    m9t10_07_evBoxOk 6 ⟨2707, 2715, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_166 :
    m9t10_07_evBoxOk 6 ⟨2715, 2723, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_167 :
    m9t10_07_evBoxOk 6 ⟨2723, 2731, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_168 :
    m9t10_07_evBoxOk 6 ⟨2731, 2739, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_169 :
    m9t10_07_evBoxOk 6 ⟨2739, 2747, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_170 :
    m9t10_07_evBoxOk 6 ⟨2747, 2755, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_171 :
    m9t10_07_evBoxOk 6 ⟨2755, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_172 :
    m9t10_07_evBoxOk 6 ⟨2763, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_173 :
    m9t10_07_evBoxOk 6 ⟨2771, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_174 :
    m9t10_07_evBoxOk 6 ⟨2779, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_175 :
    m9t10_07_evBoxOk 6 ⟨2787, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_176 :
    m9t10_07_evBoxOk 6 ⟨2795, 2803, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_177 :
    m9t10_07_evBoxOk 6 ⟨2803, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_178 :
    m9t10_07_evBoxOk 6 ⟨2811, 2819, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_179 :
    m9t10_07_evBoxOk 6 ⟨2819, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_180 :
    m9t10_07_evBoxOk 6 ⟨2827, 2835, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_181 :
    m9t10_07_evBoxOk 6 ⟨2835, 2843, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_182 :
    m9t10_07_evBoxOk 6 ⟨2843, 2851, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_183 :
    m9t10_07_evBoxOk 6 ⟨2851, 2859, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_184 :
    m9t10_07_evBoxOk 6 ⟨2859, 2867, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_185 :
    m9t10_07_evBoxOk 6 ⟨2867, 2875, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_186 :
    m9t10_07_evBoxOk 6 ⟨2875, 2883, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_187 :
    m9t10_07_evBoxOk 6 ⟨2883, 2891, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_188 :
    m9t10_07_evBoxOk 6 ⟨2891, 2899, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_189 :
    m9t10_07_evBoxOk 6 ⟨2899, 2907, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_190 :
    m9t10_07_evBoxOk 6 ⟨2907, 2915, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_191 :
    m9t10_07_evBoxOk 6 ⟨2915, 2923, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_192 :
    m9t10_07_evBoxOk 6 ⟨2923, 2931, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_193 :
    m9t10_07_evBoxOk 6 ⟨2931, 2939, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_194 :
    m9t10_07_evBoxOk 6 ⟨2939, 2947, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_195 :
    m9t10_07_evBoxOk 6 ⟨2947, 2955, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_196 :
    m9t10_07_evBoxOk 6 ⟨2955, 2963, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_197 :
    m9t10_07_evBoxOk 6 ⟨2963, 2971, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_198 :
    m9t10_07_evBoxOk 6 ⟨2971, 2979, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_199 :
    m9t10_07_evBoxOk 6 ⟨2979, 2987, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_200 :
    m9t10_07_evBoxOk 6 ⟨2987, 2995, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_201 :
    m9t10_07_evBoxOk 6 ⟨2995, 3003, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_202 :
    m9t10_07_evBoxOk 6 ⟨3003, 3011, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_203 :
    m9t10_07_evBoxOk 6 ⟨3011, 3019, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_204 :
    m9t10_07_evBoxOk 6 ⟨3019, 3027, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_205 :
    m9t10_07_evBoxOk 6 ⟨3027, 3035, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_206 :
    m9t10_07_evBoxOk 6 ⟨3035, 3043, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_207 :
    m9t10_07_evBoxOk 6 ⟨3043, 3051, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_208 :
    m9t10_07_evBoxOk 6 ⟨3051, 3059, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_209 :
    m9t10_07_evBoxOk 6 ⟨3059, 3067, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_210 :
    m9t10_07_evBoxOk 6 ⟨3067, 3075, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_211 :
    m9t10_07_evBoxOk 6 ⟨3075, 3083, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_212 :
    m9t10_07_evBoxOk 6 ⟨3083, 3091, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_213 :
    m9t10_07_evBoxOk 6 ⟨3091, 3099, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_214 :
    m9t10_07_evBoxOk 6 ⟨3099, 3107, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_215 :
    m9t10_07_evBoxOk 6 ⟨3107, 3115, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_216 :
    m9t10_07_evBoxOk 6 ⟨3115, 3123, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_217 :
    m9t10_07_evBoxOk 6 ⟨3123, 3131, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_218 :
    m9t10_07_evBoxOk 6 ⟨3131, 3139, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_219 :
    m9t10_07_evBoxOk 6 ⟨3139, 3147, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_220 :
    m9t10_07_evBoxOk 6 ⟨3147, 3155, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_221 :
    m9t10_07_evBoxOk 6 ⟨3155, 3163, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_222 :
    m9t10_07_evBoxOk 6 ⟨3163, 3171, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_223 :
    m9t10_07_evBoxOk 6 ⟨3171, 3179, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_224 :
    m9t10_07_evBoxOk 6 ⟨3179, 3187, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_225 :
    m9t10_07_evBoxOk 6 ⟨3187, 3195, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_226 :
    m9t10_07_evBoxOk 6 ⟨3195, 3203, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_227 :
    m9t10_07_evBoxOk 6 ⟨3203, 3211, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_228 :
    m9t10_07_evBoxOk 6 ⟨3211, 3219, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_229 :
    m9t10_07_evBoxOk 6 ⟨3219, 3235, 256, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_230 :
    m9t10_07_evBoxOk 6 ⟨3235, 3251, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_231 :
    m9t10_07_evBoxOk 6 ⟨3251, 3267, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_232 :
    m9t10_07_evBoxOk 6 ⟨3267, 3283, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_233 :
    m9t10_07_evBoxOk 6 ⟨3283, 3299, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_234 :
    m9t10_07_evBoxOk 6 ⟨3299, 3315, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_235 :
    m9t10_07_evBoxOk 6 ⟨3315, 3331, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_236 :
    m9t10_07_evBoxOk 6 ⟨3331, 3347, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_237 :
    m9t10_07_evBoxOk 6 ⟨3347, 3363, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_238 :
    m9t10_07_evBoxOk 6 ⟨3363, 3379, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_239 :
    m9t10_07_evBoxOk 6 ⟨3379, 3395, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_240 :
    m9t10_07_evBoxOk 6 ⟨3395, 3411, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_241 :
    m9t10_07_evBoxOk 6 ⟨3411, 3427, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_242 :
    m9t10_07_evBoxOk 6 ⟨3427, 3443, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_243 :
    m9t10_07_evBoxOk 6 ⟨3443, 3459, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_244 :
    m9t10_07_evBoxOk 6 ⟨3459, 3475, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_245 :
    m9t10_07_evBoxOk 6 ⟨3475, 3491, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_246 :
    m9t10_07_evBoxOk 6 ⟨3491, 3507, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_247 :
    m9t10_07_evBoxOk 6 ⟨3507, 3523, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_248 :
    m9t10_07_evBoxOk 6 ⟨3523, 3555, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_249 :
    m9t10_07_evBoxOk 6 ⟨3555, 3587, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_250 :
    m9t10_07_evBoxOk 6 ⟨3587, 3619, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_251 :
    m9t10_07_evBoxOk 6 ⟨3619, 3651, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_252 :
    m9t10_07_evBoxOk 6 ⟨3651, 3683, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_253 :
    m9t10_07_evBoxOk 6 ⟨3683, 3715, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_254 :
    m9t10_07_evBoxOk 6 ⟨3715, 3747, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_255 :
    m9t10_07_evBoxOk 6 ⟨3747, 3779, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_256 :
    m9t10_07_evBoxOk 6 ⟨3779, 3811, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_257 :
    m9t10_07_evBoxOk 6 ⟨3811, 3843, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_258 :
    m9t10_07_evBoxOk 6 ⟨3843, 3875, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_259 :
    m9t10_07_evBoxOk 6 ⟨3875, 3907, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_260 :
    m9t10_07_evBoxOk 6 ⟨3907, 3939, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_261 :
    m9t10_07_evBoxOk 6 ⟨3939, 3971, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_262 :
    m9t10_07_evBoxOk 6 ⟨3971, 4003, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_263 :
    m9t10_07_evBoxOk 6 ⟨4003, 4035, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_264 :
    m9t10_07_evBoxOk 6 ⟨4035, 4099, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_265 :
    m9t10_07_evBoxOk 6 ⟨4099, 4163, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_266 :
    m9t10_07_evBoxOk 6 ⟨4163, 4227, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_267 :
    m9t10_07_evBoxOk 6 ⟨4227, 4291, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_268 :
    m9t10_07_evBoxOk 6 ⟨4291, 4355, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_269 :
    m9t10_07_evBoxOk 6 ⟨4355, 4419, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_270 :
    m9t10_07_evBoxOk 6 ⟨4419, 4483, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_271 :
    m9t10_07_evBoxOk 6 ⟨4483, 4547, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_272 :
    m9t10_07_evBoxOk 6 ⟨4547, 4611, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_273 :
    m9t10_07_evBoxOk 6 ⟨4611, 4675, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_274 :
    m9t10_07_evBoxOk 6 ⟨4675, 4739, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_275 :
    m9t10_07_evBoxOk 6 ⟨4739, 4803, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_276 :
    m9t10_07_evBoxOk 6 ⟨4803, 4867, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_277 :
    m9t10_07_evBoxOk 6 ⟨4867, 4931, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_278 :
    m9t10_07_evBoxOk 6 ⟨4931, 4995, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_279 :
    m9t10_07_evBoxOk 6 ⟨4995, 5059, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_280 :
    m9t10_07_evBoxOk 6 ⟨5059, 5187, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_281 :
    m9t10_07_evBoxOk 6 ⟨5187, 5315, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_282 :
    m9t10_07_evBoxOk 6 ⟨5315, 5443, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_283 :
    m9t10_07_evBoxOk 6 ⟨5443, 5571, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_284 :
    m9t10_07_evBoxOk 6 ⟨5571, 5699, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_285 :
    m9t10_07_evBoxOk 6 ⟨5699, 5827, 256, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_286 :
    m9t10_07_evBoxOk 6 ⟨5827, 5955, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_287 :
    m9t10_07_evBoxOk 6 ⟨5955, 6083, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_288 :
    m9t10_07_evBoxOk 6 ⟨6083, 6211, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_289 :
    m9t10_07_evBoxOk 6 ⟨6211, 6339, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_290 :
    m9t10_07_evBoxOk 6 ⟨6339, 6467, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_291 :
    m9t10_07_evBoxOk 6 ⟨6467, 6595, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_292 :
    m9t10_07_evBoxOk 6 ⟨6595, 6723, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_293 :
    m9t10_07_evBoxOk 6 ⟨6723, 6851, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_294 :
    m9t10_07_evBoxOk 6 ⟨6851, 6979, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_295 :
    m9t10_07_evBoxOk 6 ⟨6979, 7107, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_296 :
    m9t10_07_evBoxOk 6 ⟨7107, 7235, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_297 :
    m9t10_07_evBoxOk 6 ⟨7235, 7363, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_298 :
    m9t10_07_evBoxOk 6 ⟨7363, 7619, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_299 :
    m9t10_07_evBoxOk 6 ⟨7619, 7875, 256, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_300 :
    m9t10_07_evBoxOk 6 ⟨7875, 8131, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_301 :
    m9t10_07_evBoxOk 6 ⟨8131, 8387, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_302 :
    m9t10_07_evBoxOk 6 ⟨8387, 8643, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_303 :
    m9t10_07_evBoxOk 6 ⟨8643, 8899, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_304 :
    m9t10_07_evBoxOk 6 ⟨8899, 9155, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_305 :
    m9t10_07_evBoxOk 6 ⟨9155, 9411, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_306 :
    m9t10_07_evBoxOk 6 ⟨9411, 9667, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_307 :
    m9t10_07_evBoxOk 6 ⟨9667, 9923, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_308 :
    m9t10_07_evBoxOk 6 ⟨9923, 10179, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_309 :
    m9t10_07_evBoxOk 6 ⟨10179, 10435, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_310 :
    m9t10_07_evBoxOk 6 ⟨10435, 10691, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_311 :
    m9t10_07_evBoxOk 6 ⟨10691, 10947, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_312 :
    m9t10_07_evBoxOk 6 ⟨10947, 11203, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_313 :
    m9t10_07_evBoxOk 6 ⟨11203, 11459, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_314 :
    m9t10_07_evBoxOk 6 ⟨11459, 11715, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_315 :
    m9t10_07_evBoxOk 6 ⟨11715, 11971, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_316 :
    m9t10_07_evBoxOk 6 ⟨11971, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t10_07_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      2139 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      7 1 (m9t10_07_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_59 <|
  hr
private theorem m9t10_07_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      2523 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      2139 256 (m9t10_07_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_119 <|
  hr
private theorem m9t10_07_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      2827 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      2523 256 (m9t10_07_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_179 <|
  hr
private theorem m9t10_07_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      3395 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      2827 256 (m9t10_07_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_239 <|
  hr
private theorem m9t10_07_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      7875 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      3395 256 (m9t10_07_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_299 <|
  hr
private theorem m9t10_07_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      7875 256 m9t10_07_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t10_07_ev6_316 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t10_07_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_m11 m9t10_07_m12 m9t10_07_m22
      m9t10_07_m11Col m9t10_07_m12Col m9t10_07_m22Col
      m9t10_07_hsI m9t10_07_hσI m9t10_07_heI
      6 48 1
      7 1 m9t10_07_ev6_boxes = true :=
  m9t10_07_ev6_ok_s0 <|
  m9t10_07_ev6_ok_s1 <|
  m9t10_07_ev6_ok_s2 <|
  m9t10_07_ev6_ok_s3 <|
  m9t10_07_ev6_ok_s4 <|
  m9t10_07_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
