/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aaCore

/-!
# Single-Correlator Spinning Continuum Chunk 2 for `[0.500000, 0.500750], e >= 1.0900` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS1aa` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1aa_sp6_0 :
    ltS1aa_boxOk 6 ⟨1792, 1793, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_1 :
    ltS1aa_boxOk 6 ⟨1793, 1794, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_2 :
    ltS1aa_boxOk 6 ⟨1794, 1795, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_3 :
    ltS1aa_boxOk 6 ⟨1795, 1796, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_4 :
    ltS1aa_boxOk 6 ⟨1796, 1797, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_5 :
    ltS1aa_boxOk 6 ⟨1797, 1798, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_6 :
    ltS1aa_boxOk 6 ⟨1798, 1799, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_7 :
    ltS1aa_boxOk 6 ⟨1799, 1801, 256, 17, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_8 :
    ltS1aa_boxOk 6 ⟨1801, 1803, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_9 :
    ltS1aa_boxOk 6 ⟨1803, 1805, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_10 :
    ltS1aa_boxOk 6 ⟨1805, 1807, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_11 :
    ltS1aa_boxOk 6 ⟨1807, 1809, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_12 :
    ltS1aa_boxOk 6 ⟨1809, 1811, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_13 :
    ltS1aa_boxOk 6 ⟨1811, 1813, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_14 :
    ltS1aa_boxOk 6 ⟨1813, 1815, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_15 :
    ltS1aa_boxOk 6 ⟨1815, 1817, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_16 :
    ltS1aa_boxOk 6 ⟨1817, 1819, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_17 :
    ltS1aa_boxOk 6 ⟨1819, 1821, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_18 :
    ltS1aa_boxOk 6 ⟨1821, 1823, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_19 :
    ltS1aa_boxOk 6 ⟨1823, 1825, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_20 :
    ltS1aa_boxOk 6 ⟨1825, 1829, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_21 :
    ltS1aa_boxOk 6 ⟨1829, 1833, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_22 :
    ltS1aa_boxOk 6 ⟨1833, 1837, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_23 :
    ltS1aa_boxOk 6 ⟨1837, 1841, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_24 :
    ltS1aa_boxOk 6 ⟨1841, 1845, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_25 :
    ltS1aa_boxOk 6 ⟨1845, 1849, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_26 :
    ltS1aa_boxOk 6 ⟨1849, 1853, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_27 :
    ltS1aa_boxOk 6 ⟨1853, 1857, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_28 :
    ltS1aa_boxOk 6 ⟨1857, 1861, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_29 :
    ltS1aa_boxOk 6 ⟨1861, 1865, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_30 :
    ltS1aa_boxOk 6 ⟨1865, 1869, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_31 :
    ltS1aa_boxOk 6 ⟨1869, 1873, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_32 :
    ltS1aa_boxOk 6 ⟨1873, 1877, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_33 :
    ltS1aa_boxOk 6 ⟨1877, 1881, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_34 :
    ltS1aa_boxOk 6 ⟨1881, 1885, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_35 :
    ltS1aa_boxOk 6 ⟨1885, 1889, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_36 :
    ltS1aa_boxOk 6 ⟨1889, 1893, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_37 :
    ltS1aa_boxOk 6 ⟨1893, 1897, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_38 :
    ltS1aa_boxOk 6 ⟨1897, 1901, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_39 :
    ltS1aa_boxOk 6 ⟨1901, 1905, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_40 :
    ltS1aa_boxOk 6 ⟨1905, 1913, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_41 :
    ltS1aa_boxOk 6 ⟨1913, 1921, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_42 :
    ltS1aa_boxOk 6 ⟨1921, 1929, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_43 :
    ltS1aa_boxOk 6 ⟨1929, 1937, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_44 :
    ltS1aa_boxOk 6 ⟨1937, 1945, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_45 :
    ltS1aa_boxOk 6 ⟨1945, 1953, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_46 :
    ltS1aa_boxOk 6 ⟨1953, 1961, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_47 :
    ltS1aa_boxOk 6 ⟨1961, 1969, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_48 :
    ltS1aa_boxOk 6 ⟨1969, 1977, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_49 :
    ltS1aa_boxOk 6 ⟨1977, 1985, 256, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_50 :
    ltS1aa_boxOk 6 ⟨1985, 1993, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_51 :
    ltS1aa_boxOk 6 ⟨1993, 2001, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_52 :
    ltS1aa_boxOk 6 ⟨2001, 2009, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_53 :
    ltS1aa_boxOk 6 ⟨2009, 2017, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_54 :
    ltS1aa_boxOk 6 ⟨2017, 2025, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_55 :
    ltS1aa_boxOk 6 ⟨2025, 2033, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_56 :
    ltS1aa_boxOk 6 ⟨2033, 2041, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_57 :
    ltS1aa_boxOk 6 ⟨2041, 2049, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_58 :
    ltS1aa_boxOk 6 ⟨2049, 2057, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_59 :
    ltS1aa_boxOk 6 ⟨2057, 2065, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_60 :
    ltS1aa_boxOk 6 ⟨2065, 2073, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_61 :
    ltS1aa_boxOk 6 ⟨2073, 2081, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_62 :
    ltS1aa_boxOk 6 ⟨2081, 2089, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_63 :
    ltS1aa_boxOk 6 ⟨2089, 2097, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_64 :
    ltS1aa_boxOk 6 ⟨2097, 2105, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_65 :
    ltS1aa_boxOk 6 ⟨2105, 2113, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_66 :
    ltS1aa_boxOk 6 ⟨2113, 2121, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_67 :
    ltS1aa_boxOk 6 ⟨2121, 2129, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_68 :
    ltS1aa_boxOk 6 ⟨2129, 2137, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_69 :
    ltS1aa_boxOk 6 ⟨2137, 2145, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_70 :
    ltS1aa_boxOk 6 ⟨2145, 2153, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_71 :
    ltS1aa_boxOk 6 ⟨2153, 2161, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_72 :
    ltS1aa_boxOk 6 ⟨2161, 2169, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_73 :
    ltS1aa_boxOk 6 ⟨2169, 2177, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_74 :
    ltS1aa_boxOk 6 ⟨2177, 2185, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_75 :
    ltS1aa_boxOk 6 ⟨2185, 2193, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_76 :
    ltS1aa_boxOk 6 ⟨2193, 2201, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_77 :
    ltS1aa_boxOk 6 ⟨2201, 2209, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_78 :
    ltS1aa_boxOk 6 ⟨2209, 2217, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_79 :
    ltS1aa_boxOk 6 ⟨2217, 2233, 256, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_80 :
    ltS1aa_boxOk 6 ⟨2233, 2249, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_81 :
    ltS1aa_boxOk 6 ⟨2249, 2265, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_82 :
    ltS1aa_boxOk 6 ⟨2265, 2281, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_83 :
    ltS1aa_boxOk 6 ⟨2281, 2297, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_84 :
    ltS1aa_boxOk 6 ⟨2297, 2313, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_85 :
    ltS1aa_boxOk 6 ⟨2313, 2329, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_86 :
    ltS1aa_boxOk 6 ⟨2329, 2345, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_87 :
    ltS1aa_boxOk 6 ⟨2345, 2361, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_88 :
    ltS1aa_boxOk 6 ⟨2361, 2377, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_89 :
    ltS1aa_boxOk 6 ⟨2377, 2393, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_90 :
    ltS1aa_boxOk 6 ⟨2393, 2409, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_91 :
    ltS1aa_boxOk 6 ⟨2409, 2425, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_92 :
    ltS1aa_boxOk 6 ⟨2425, 2441, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_93 :
    ltS1aa_boxOk 6 ⟨2441, 2457, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_94 :
    ltS1aa_boxOk 6 ⟨2457, 2473, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_95 :
    ltS1aa_boxOk 6 ⟨2473, 2489, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_96 :
    ltS1aa_boxOk 6 ⟨2489, 2505, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_97 :
    ltS1aa_boxOk 6 ⟨2505, 2521, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_98 :
    ltS1aa_boxOk 6 ⟨2521, 2537, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_99 :
    ltS1aa_boxOk 6 ⟨2537, 2553, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_100 :
    ltS1aa_boxOk 6 ⟨2553, 2569, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_101 :
    ltS1aa_boxOk 6 ⟨2569, 2585, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_102 :
    ltS1aa_boxOk 6 ⟨2585, 2601, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_103 :
    ltS1aa_boxOk 6 ⟨2601, 2617, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_104 :
    ltS1aa_boxOk 6 ⟨2617, 2633, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_105 :
    ltS1aa_boxOk 6 ⟨2633, 2649, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_106 :
    ltS1aa_boxOk 6 ⟨2649, 2681, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_107 :
    ltS1aa_boxOk 6 ⟨2681, 2713, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_108 :
    ltS1aa_boxOk 6 ⟨2713, 2745, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_109 :
    ltS1aa_boxOk 6 ⟨2745, 2777, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_110 :
    ltS1aa_boxOk 6 ⟨2777, 2809, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_111 :
    ltS1aa_boxOk 6 ⟨2809, 2841, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_112 :
    ltS1aa_boxOk 6 ⟨2841, 2873, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_113 :
    ltS1aa_boxOk 6 ⟨2873, 2905, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_114 :
    ltS1aa_boxOk 6 ⟨2905, 2937, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_115 :
    ltS1aa_boxOk 6 ⟨2937, 2969, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_116 :
    ltS1aa_boxOk 6 ⟨2969, 3001, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_117 :
    ltS1aa_boxOk 6 ⟨3001, 3033, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_118 :
    ltS1aa_boxOk 6 ⟨3033, 3065, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_119 :
    ltS1aa_boxOk 6 ⟨3065, 3097, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_120 :
    ltS1aa_boxOk 6 ⟨3097, 3129, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_121 :
    ltS1aa_boxOk 6 ⟨3129, 3161, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_122 :
    ltS1aa_boxOk 6 ⟨3161, 3193, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_123 :
    ltS1aa_boxOk 6 ⟨3193, 3257, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_124 :
    ltS1aa_boxOk 6 ⟨3257, 3321, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_125 :
    ltS1aa_boxOk 6 ⟨3321, 3385, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_126 :
    ltS1aa_boxOk 6 ⟨3385, 3449, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_127 :
    ltS1aa_boxOk 6 ⟨3449, 3513, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_128 :
    ltS1aa_boxOk 6 ⟨3513, 3577, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_129 :
    ltS1aa_boxOk 6 ⟨3577, 3641, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_130 :
    ltS1aa_boxOk 6 ⟨3641, 3705, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_131 :
    ltS1aa_boxOk 6 ⟨3705, 3769, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_132 :
    ltS1aa_boxOk 6 ⟨3769, 3833, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_133 :
    ltS1aa_boxOk 6 ⟨3833, 3897, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_134 :
    ltS1aa_boxOk 6 ⟨3897, 3961, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_135 :
    ltS1aa_boxOk 6 ⟨3961, 4025, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_136 :
    ltS1aa_boxOk 6 ⟨4025, 4153, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_137 :
    ltS1aa_boxOk 6 ⟨4153, 4281, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_138 :
    ltS1aa_boxOk 6 ⟨4281, 4409, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_139 :
    ltS1aa_boxOk 6 ⟨4409, 4537, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_140 :
    ltS1aa_boxOk 6 ⟨4537, 4665, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_141 :
    ltS1aa_boxOk 6 ⟨4665, 4793, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_142 :
    ltS1aa_boxOk 6 ⟨4793, 4921, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_143 :
    ltS1aa_boxOk 6 ⟨4921, 5049, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_144 :
    ltS1aa_boxOk 6 ⟨5049, 5177, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_145 :
    ltS1aa_boxOk 6 ⟨5177, 5305, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_146 :
    ltS1aa_boxOk 6 ⟨5305, 5433, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_147 :
    ltS1aa_boxOk 6 ⟨5433, 5689, 256, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_148 :
    ltS1aa_boxOk 6 ⟨5689, 5945, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_149 :
    ltS1aa_boxOk 6 ⟨5945, 6201, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_150 :
    ltS1aa_boxOk 6 ⟨6201, 6457, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_151 :
    ltS1aa_boxOk 6 ⟨6457, 6713, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_152 :
    ltS1aa_boxOk 6 ⟨6713, 6969, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_153 :
    ltS1aa_boxOk 6 ⟨6969, 7225, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_154 :
    ltS1aa_boxOk 6 ⟨7225, 7481, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_155 :
    ltS1aa_boxOk 6 ⟨7481, 7737, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_156 :
    ltS1aa_boxOk 6 ⟨7737, 7993, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_157 :
    ltS1aa_boxOk 6 ⟨7993, 8505, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_158 :
    ltS1aa_boxOk 6 ⟨8505, 9017, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_159 :
    ltS1aa_boxOk 6 ⟨9017, 9529, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_160 :
    ltS1aa_boxOk 6 ⟨19058, 19769, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_161 :
    ltS1aa_boxOk 6 ⟨19769, 20480, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      6 40 1
      2065 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      6 40 1
      7 1 (ltS1aa_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_59 <|
  hr
private theorem ltS1aa_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      6 40 1
      3097 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      6 40 1
      2065 256 (ltS1aa_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_119 <|
  hr
private theorem ltS1aa_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      6 40 1
      3097 256 ltS1aa_sp6_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp6_161 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1aa_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      6 40 1
      7 1 ltS1aa_sp6_boxes = true :=
  ltS1aa_sp6_ok_s0 <|
  ltS1aa_sp6_ok_s1 <|
  ltS1aa_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
