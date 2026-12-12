/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aCore

/-!
# Single Spin Chunk 2 for `[0.5016875, 0.50178125] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS1baa1a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa1a_sp6_0 :
    ltS1baa1a_boxOk 6 ⟨3584, 3585, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_1 :
    ltS1baa1a_boxOk 6 ⟨3585, 3586, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_2 :
    ltS1baa1a_boxOk 6 ⟨3586, 3587, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_3 :
    ltS1baa1a_boxOk 6 ⟨3587, 3588, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_4 :
    ltS1baa1a_boxOk 6 ⟨3588, 3589, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_5 :
    ltS1baa1a_boxOk 6 ⟨3589, 3590, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_6 :
    ltS1baa1a_boxOk 6 ⟨3590, 3591, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_7 :
    ltS1baa1a_boxOk 6 ⟨3591, 3592, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_8 :
    ltS1baa1a_boxOk 6 ⟨1796, 1797, 256, 32, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_9 :
    ltS1baa1a_boxOk 6 ⟨1797, 1798, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_10 :
    ltS1baa1a_boxOk 6 ⟨1798, 1799, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_11 :
    ltS1baa1a_boxOk 6 ⟨1799, 1800, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_12 :
    ltS1baa1a_boxOk 6 ⟨1800, 1801, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_13 :
    ltS1baa1a_boxOk 6 ⟨1801, 1802, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_14 :
    ltS1baa1a_boxOk 6 ⟨1802, 1803, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_15 :
    ltS1baa1a_boxOk 6 ⟨1803, 1805, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_16 :
    ltS1baa1a_boxOk 6 ⟨1805, 1807, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_17 :
    ltS1baa1a_boxOk 6 ⟨1807, 1809, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_18 :
    ltS1baa1a_boxOk 6 ⟨1809, 1811, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_19 :
    ltS1baa1a_boxOk 6 ⟨1811, 1813, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_20 :
    ltS1baa1a_boxOk 6 ⟨1813, 1815, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_21 :
    ltS1baa1a_boxOk 6 ⟨1815, 1817, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_22 :
    ltS1baa1a_boxOk 6 ⟨1817, 1819, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_23 :
    ltS1baa1a_boxOk 6 ⟨1819, 1821, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_24 :
    ltS1baa1a_boxOk 6 ⟨1821, 1825, 256, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_25 :
    ltS1baa1a_boxOk 6 ⟨1825, 1829, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_26 :
    ltS1baa1a_boxOk 6 ⟨1829, 1833, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_27 :
    ltS1baa1a_boxOk 6 ⟨1833, 1837, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_28 :
    ltS1baa1a_boxOk 6 ⟨1837, 1841, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_29 :
    ltS1baa1a_boxOk 6 ⟨1841, 1845, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_30 :
    ltS1baa1a_boxOk 6 ⟨1845, 1849, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_31 :
    ltS1baa1a_boxOk 6 ⟨1849, 1853, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_32 :
    ltS1baa1a_boxOk 6 ⟨1853, 1857, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_33 :
    ltS1baa1a_boxOk 6 ⟨1857, 1861, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_34 :
    ltS1baa1a_boxOk 6 ⟨1861, 1865, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_35 :
    ltS1baa1a_boxOk 6 ⟨1865, 1869, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_36 :
    ltS1baa1a_boxOk 6 ⟨1869, 1873, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_37 :
    ltS1baa1a_boxOk 6 ⟨1873, 1877, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_38 :
    ltS1baa1a_boxOk 6 ⟨1877, 1881, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_39 :
    ltS1baa1a_boxOk 6 ⟨1881, 1889, 256, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_40 :
    ltS1baa1a_boxOk 6 ⟨1889, 1897, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_41 :
    ltS1baa1a_boxOk 6 ⟨1897, 1905, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_42 :
    ltS1baa1a_boxOk 6 ⟨1905, 1913, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_43 :
    ltS1baa1a_boxOk 6 ⟨1913, 1921, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_44 :
    ltS1baa1a_boxOk 6 ⟨1921, 1929, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_45 :
    ltS1baa1a_boxOk 6 ⟨1929, 1937, 256, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_46 :
    ltS1baa1a_boxOk 6 ⟨1937, 1945, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_47 :
    ltS1baa1a_boxOk 6 ⟨1945, 1953, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_48 :
    ltS1baa1a_boxOk 6 ⟨1953, 1961, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_49 :
    ltS1baa1a_boxOk 6 ⟨1961, 1969, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_50 :
    ltS1baa1a_boxOk 6 ⟨1969, 1977, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_51 :
    ltS1baa1a_boxOk 6 ⟨1977, 1985, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_52 :
    ltS1baa1a_boxOk 6 ⟨1985, 1993, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_53 :
    ltS1baa1a_boxOk 6 ⟨1993, 2001, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_54 :
    ltS1baa1a_boxOk 6 ⟨2001, 2009, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_55 :
    ltS1baa1a_boxOk 6 ⟨2009, 2017, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_56 :
    ltS1baa1a_boxOk 6 ⟨2017, 2025, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_57 :
    ltS1baa1a_boxOk 6 ⟨2025, 2033, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_58 :
    ltS1baa1a_boxOk 6 ⟨2033, 2041, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_59 :
    ltS1baa1a_boxOk 6 ⟨2041, 2049, 256, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_60 :
    ltS1baa1a_boxOk 6 ⟨2049, 2057, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_61 :
    ltS1baa1a_boxOk 6 ⟨2057, 2065, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_62 :
    ltS1baa1a_boxOk 6 ⟨2065, 2073, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_63 :
    ltS1baa1a_boxOk 6 ⟨2073, 2081, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_64 :
    ltS1baa1a_boxOk 6 ⟨2081, 2089, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_65 :
    ltS1baa1a_boxOk 6 ⟨2089, 2097, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_66 :
    ltS1baa1a_boxOk 6 ⟨2097, 2105, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_67 :
    ltS1baa1a_boxOk 6 ⟨2105, 2113, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_68 :
    ltS1baa1a_boxOk 6 ⟨2113, 2121, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_69 :
    ltS1baa1a_boxOk 6 ⟨2121, 2129, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_70 :
    ltS1baa1a_boxOk 6 ⟨2129, 2137, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_71 :
    ltS1baa1a_boxOk 6 ⟨2137, 2145, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_72 :
    ltS1baa1a_boxOk 6 ⟨2145, 2153, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_73 :
    ltS1baa1a_boxOk 6 ⟨2153, 2161, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_74 :
    ltS1baa1a_boxOk 6 ⟨2161, 2169, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_75 :
    ltS1baa1a_boxOk 6 ⟨2169, 2177, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_76 :
    ltS1baa1a_boxOk 6 ⟨2177, 2185, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_77 :
    ltS1baa1a_boxOk 6 ⟨2185, 2193, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_78 :
    ltS1baa1a_boxOk 6 ⟨2193, 2201, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_79 :
    ltS1baa1a_boxOk 6 ⟨2201, 2209, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_80 :
    ltS1baa1a_boxOk 6 ⟨2209, 2217, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_81 :
    ltS1baa1a_boxOk 6 ⟨2217, 2225, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_82 :
    ltS1baa1a_boxOk 6 ⟨2225, 2233, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_83 :
    ltS1baa1a_boxOk 6 ⟨2233, 2241, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_84 :
    ltS1baa1a_boxOk 6 ⟨2241, 2249, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_85 :
    ltS1baa1a_boxOk 6 ⟨2249, 2257, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_86 :
    ltS1baa1a_boxOk 6 ⟨2257, 2265, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_87 :
    ltS1baa1a_boxOk 6 ⟨2265, 2273, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_88 :
    ltS1baa1a_boxOk 6 ⟨2273, 2281, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_89 :
    ltS1baa1a_boxOk 6 ⟨2281, 2289, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_90 :
    ltS1baa1a_boxOk 6 ⟨2289, 2297, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_91 :
    ltS1baa1a_boxOk 6 ⟨2297, 2305, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_92 :
    ltS1baa1a_boxOk 6 ⟨2305, 2313, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_93 :
    ltS1baa1a_boxOk 6 ⟨2313, 2321, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_94 :
    ltS1baa1a_boxOk 6 ⟨2321, 2329, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_95 :
    ltS1baa1a_boxOk 6 ⟨2329, 2337, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_96 :
    ltS1baa1a_boxOk 6 ⟨2337, 2345, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_97 :
    ltS1baa1a_boxOk 6 ⟨2345, 2353, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_98 :
    ltS1baa1a_boxOk 6 ⟨2353, 2361, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_99 :
    ltS1baa1a_boxOk 6 ⟨2361, 2369, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_100 :
    ltS1baa1a_boxOk 6 ⟨2369, 2377, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_101 :
    ltS1baa1a_boxOk 6 ⟨2377, 2385, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_102 :
    ltS1baa1a_boxOk 6 ⟨2385, 2393, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_103 :
    ltS1baa1a_boxOk 6 ⟨2393, 2401, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_104 :
    ltS1baa1a_boxOk 6 ⟨2401, 2409, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_105 :
    ltS1baa1a_boxOk 6 ⟨2409, 2413, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_106 :
    ltS1baa1a_boxOk 6 ⟨2413, 2417, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_107 :
    ltS1baa1a_boxOk 6 ⟨2417, 2421, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_108 :
    ltS1baa1a_boxOk 6 ⟨2421, 2425, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_109 :
    ltS1baa1a_boxOk 6 ⟨2425, 2429, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_110 :
    ltS1baa1a_boxOk 6 ⟨2429, 2433, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_111 :
    ltS1baa1a_boxOk 6 ⟨2433, 2437, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_112 :
    ltS1baa1a_boxOk 6 ⟨2437, 2441, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_113 :
    ltS1baa1a_boxOk 6 ⟨2441, 2445, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_114 :
    ltS1baa1a_boxOk 6 ⟨2445, 2449, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_115 :
    ltS1baa1a_boxOk 6 ⟨2449, 2453, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_116 :
    ltS1baa1a_boxOk 6 ⟨2453, 2457, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_117 :
    ltS1baa1a_boxOk 6 ⟨2457, 2461, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_118 :
    ltS1baa1a_boxOk 6 ⟨2461, 2465, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_119 :
    ltS1baa1a_boxOk 6 ⟨2465, 2469, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_120 :
    ltS1baa1a_boxOk 6 ⟨2469, 2473, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_121 :
    ltS1baa1a_boxOk 6 ⟨2473, 2477, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_122 :
    ltS1baa1a_boxOk 6 ⟨2477, 2481, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_123 :
    ltS1baa1a_boxOk 6 ⟨2481, 2485, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_124 :
    ltS1baa1a_boxOk 6 ⟨2485, 2489, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_125 :
    ltS1baa1a_boxOk 6 ⟨2489, 2493, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_126 :
    ltS1baa1a_boxOk 6 ⟨2493, 2497, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_127 :
    ltS1baa1a_boxOk 6 ⟨2497, 2501, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_128 :
    ltS1baa1a_boxOk 6 ⟨2501, 2505, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_129 :
    ltS1baa1a_boxOk 6 ⟨2505, 2509, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_130 :
    ltS1baa1a_boxOk 6 ⟨2509, 2513, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_131 :
    ltS1baa1a_boxOk 6 ⟨2513, 2517, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_132 :
    ltS1baa1a_boxOk 6 ⟨2517, 2521, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_133 :
    ltS1baa1a_boxOk 6 ⟨2521, 2525, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_134 :
    ltS1baa1a_boxOk 6 ⟨2525, 2529, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_135 :
    ltS1baa1a_boxOk 6 ⟨2529, 2533, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_136 :
    ltS1baa1a_boxOk 6 ⟨2533, 2537, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_137 :
    ltS1baa1a_boxOk 6 ⟨2537, 2541, 256, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_138 :
    ltS1baa1a_boxOk 6 ⟨2541, 2545, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_139 :
    ltS1baa1a_boxOk 6 ⟨2545, 2549, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_140 :
    ltS1baa1a_boxOk 6 ⟨2549, 2553, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_141 :
    ltS1baa1a_boxOk 6 ⟨2553, 2557, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_142 :
    ltS1baa1a_boxOk 6 ⟨2557, 2561, 256, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_143 :
    ltS1baa1a_boxOk 6 ⟨2561, 2569, 256, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_144 :
    ltS1baa1a_boxOk 6 ⟨2569, 2577, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_145 :
    ltS1baa1a_boxOk 6 ⟨2577, 2585, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_146 :
    ltS1baa1a_boxOk 6 ⟨2585, 2593, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_147 :
    ltS1baa1a_boxOk 6 ⟨2593, 2601, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_148 :
    ltS1baa1a_boxOk 6 ⟨2601, 2609, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_149 :
    ltS1baa1a_boxOk 6 ⟨2609, 2617, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_150 :
    ltS1baa1a_boxOk 6 ⟨2617, 2625, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_151 :
    ltS1baa1a_boxOk 6 ⟨2625, 2633, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_152 :
    ltS1baa1a_boxOk 6 ⟨2633, 2641, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_153 :
    ltS1baa1a_boxOk 6 ⟨2641, 2649, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_154 :
    ltS1baa1a_boxOk 6 ⟨2649, 2657, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_155 :
    ltS1baa1a_boxOk 6 ⟨2657, 2665, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_156 :
    ltS1baa1a_boxOk 6 ⟨2665, 2673, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_157 :
    ltS1baa1a_boxOk 6 ⟨2673, 2681, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_158 :
    ltS1baa1a_boxOk 6 ⟨2681, 2697, 256, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_159 :
    ltS1baa1a_boxOk 6 ⟨2697, 2713, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_160 :
    ltS1baa1a_boxOk 6 ⟨2713, 2729, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_161 :
    ltS1baa1a_boxOk 6 ⟨2729, 2745, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_162 :
    ltS1baa1a_boxOk 6 ⟨2745, 2761, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_163 :
    ltS1baa1a_boxOk 6 ⟨2761, 2777, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_164 :
    ltS1baa1a_boxOk 6 ⟨2777, 2793, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_165 :
    ltS1baa1a_boxOk 6 ⟨2793, 2809, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_166 :
    ltS1baa1a_boxOk 6 ⟨2809, 2825, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_167 :
    ltS1baa1a_boxOk 6 ⟨2825, 2841, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_168 :
    ltS1baa1a_boxOk 6 ⟨2841, 2857, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_169 :
    ltS1baa1a_boxOk 6 ⟨2857, 2873, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_170 :
    ltS1baa1a_boxOk 6 ⟨2873, 2889, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_171 :
    ltS1baa1a_boxOk 6 ⟨2889, 2905, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_172 :
    ltS1baa1a_boxOk 6 ⟨2905, 2921, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_173 :
    ltS1baa1a_boxOk 6 ⟨2921, 2953, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_174 :
    ltS1baa1a_boxOk 6 ⟨2953, 2985, 256, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_175 :
    ltS1baa1a_boxOk 6 ⟨2985, 3017, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_176 :
    ltS1baa1a_boxOk 6 ⟨3017, 3049, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_177 :
    ltS1baa1a_boxOk 6 ⟨3049, 3081, 256, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_178 :
    ltS1baa1a_boxOk 6 ⟨3081, 3113, 256, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_179 :
    ltS1baa1a_boxOk 6 ⟨3113, 3145, 256, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_180 :
    ltS1baa1a_boxOk 6 ⟨3145, 3177, 256, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_181 :
    ltS1baa1a_boxOk 6 ⟨3177, 3209, 256, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_182 :
    ltS1baa1a_boxOk 6 ⟨3209, 3241, 256, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_183 :
    ltS1baa1a_boxOk 6 ⟨3241, 3273, 256, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_184 :
    ltS1baa1a_boxOk 6 ⟨3273, 3305, 256, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_185 :
    ltS1baa1a_boxOk 6 ⟨3305, 3337, 256, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_186 :
    ltS1baa1a_boxOk 6 ⟨3337, 3369, 256, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_187 :
    ltS1baa1a_boxOk 6 ⟨3369, 3401, 256, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_188 :
    ltS1baa1a_boxOk 6 ⟨3401, 3465, 256, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_189 :
    ltS1baa1a_boxOk 6 ⟨3465, 3529, 256, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_190 :
    ltS1baa1a_boxOk 6 ⟨3529, 3593, 256, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_191 :
    ltS1baa1a_boxOk 6 ⟨3593, 3657, 256, 28, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_192 :
    ltS1baa1a_boxOk 6 ⟨3657, 3721, 256, 28, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_193 :
    ltS1baa1a_boxOk 6 ⟨3721, 3785, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_194 :
    ltS1baa1a_boxOk 6 ⟨3785, 3849, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_195 :
    ltS1baa1a_boxOk 6 ⟨3849, 3913, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_196 :
    ltS1baa1a_boxOk 6 ⟨3913, 3977, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_197 :
    ltS1baa1a_boxOk 6 ⟨3977, 4041, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_198 :
    ltS1baa1a_boxOk 6 ⟨4041, 4105, 256, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_199 :
    ltS1baa1a_boxOk 6 ⟨4105, 4169, 256, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_200 :
    ltS1baa1a_boxOk 6 ⟨4169, 4233, 256, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_201 :
    ltS1baa1a_boxOk 6 ⟨4233, 4361, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_202 :
    ltS1baa1a_boxOk 6 ⟨4361, 4489, 256, 27, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_203 :
    ltS1baa1a_boxOk 6 ⟨4489, 4617, 256, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_204 :
    ltS1baa1a_boxOk 6 ⟨4617, 4745, 256, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_205 :
    ltS1baa1a_boxOk 6 ⟨4745, 4873, 256, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_206 :
    ltS1baa1a_boxOk 6 ⟨4873, 5001, 256, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_207 :
    ltS1baa1a_boxOk 6 ⟨5001, 5129, 256, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_208 :
    ltS1baa1a_boxOk 6 ⟨5129, 5257, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_209 :
    ltS1baa1a_boxOk 6 ⟨5257, 5385, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_210 :
    ltS1baa1a_boxOk 6 ⟨5385, 5513, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_211 :
    ltS1baa1a_boxOk 6 ⟨5513, 5641, 256, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_212 :
    ltS1baa1a_boxOk 6 ⟨5641, 5769, 256, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_213 :
    ltS1baa1a_boxOk 6 ⟨5769, 5897, 256, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_214 :
    ltS1baa1a_boxOk 6 ⟨5897, 6153, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_215 :
    ltS1baa1a_boxOk 6 ⟨6153, 6409, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_216 :
    ltS1baa1a_boxOk 6 ⟨6409, 6665, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_217 :
    ltS1baa1a_boxOk 6 ⟨6665, 6921, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_218 :
    ltS1baa1a_boxOk 6 ⟨6921, 7177, 256, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_219 :
    ltS1baa1a_boxOk 6 ⟨7177, 7433, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_220 :
    ltS1baa1a_boxOk 6 ⟨7433, 7689, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_221 :
    ltS1baa1a_boxOk 6 ⟨7689, 7945, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_222 :
    ltS1baa1a_boxOk 6 ⟨7945, 8201, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_223 :
    ltS1baa1a_boxOk 6 ⟨8201, 8457, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_224 :
    ltS1baa1a_boxOk 6 ⟨8457, 8713, 256, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_225 :
    ltS1baa1a_boxOk 6 ⟨8713, 9225, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_226 :
    ltS1baa1a_boxOk 6 ⟨9225, 9737, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_227 :
    ltS1baa1a_boxOk 6 ⟨9737, 10249, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_228 :
    ltS1baa1a_boxOk 6 ⟨10249, 10761, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_229 :
    ltS1baa1a_boxOk 6 ⟨10761, 11273, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_230 :
    ltS1baa1a_boxOk 6 ⟨11273, 11785, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_231 :
    ltS1baa1a_boxOk 6 ⟨11785, 12297, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_232 :
    ltS1baa1a_boxOk 6 ⟨12297, 12809, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_233 :
    ltS1baa1a_boxOk 6 ⟨12809, 13321, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_234 :
    ltS1baa1a_boxOk 6 ⟨13321, 13833, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_235 :
    ltS1baa1a_boxOk 6 ⟨13833, 14345, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_236 :
    ltS1baa1a_boxOk 6 ⟨14345, 14857, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_237 :
    ltS1baa1a_boxOk 6 ⟨14857, 15881, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_238 :
    ltS1baa1a_boxOk 6 ⟨31762, 33801, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_239 :
    ltS1baa1a_boxOk 6 ⟨33801, 35840, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      6 70 1
      2049 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      6 70 1
      7 1 (ltS1baa1a_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_59 <|
  hr
private theorem ltS1baa1a_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      6 70 1
      2469 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      6 70 1
      2049 256 (ltS1baa1a_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_119 <|
  hr
private theorem ltS1baa1a_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      6 70 1
      3145 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      6 70 1
      2469 256 (ltS1baa1a_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_179 <|
  hr
private theorem ltS1baa1a_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      6 70 1
      3145 256 ltS1baa1a_sp6_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp6_239 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1baa1a_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      6 70 1
      7 1 ltS1baa1a_sp6_boxes = true :=
  ltS1baa1a_sp6_ok_s0 <|
  ltS1baa1a_sp6_ok_s1 <|
  ltS1baa1a_sp6_ok_s2 <|
  ltS1baa1a_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
