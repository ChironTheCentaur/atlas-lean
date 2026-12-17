/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS24Core

/-!
# Single Spin Chunk 6 for `[0.5048, 0.5051] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `ltS24` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS24_sp14_0 :
    ltS24_boxOk 14 ⟨1920, 1921, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_1 :
    ltS24_boxOk 14 ⟨1921, 1922, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_2 :
    ltS24_boxOk 14 ⟨1922, 1923, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_3 :
    ltS24_boxOk 14 ⟨1923, 1925, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_4 :
    ltS24_boxOk 14 ⟨1925, 1927, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_5 :
    ltS24_boxOk 14 ⟨1927, 1929, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_6 :
    ltS24_boxOk 14 ⟨1929, 1931, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_7 :
    ltS24_boxOk 14 ⟨1931, 1933, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_8 :
    ltS24_boxOk 14 ⟨1933, 1935, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_9 :
    ltS24_boxOk 14 ⟨1935, 1937, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_10 :
    ltS24_boxOk 14 ⟨1937, 1939, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_11 :
    ltS24_boxOk 14 ⟨1939, 1941, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_12 :
    ltS24_boxOk 14 ⟨1941, 1943, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_13 :
    ltS24_boxOk 14 ⟨1943, 1945, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_14 :
    ltS24_boxOk 14 ⟨1945, 1947, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_15 :
    ltS24_boxOk 14 ⟨1947, 1951, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_16 :
    ltS24_boxOk 14 ⟨1951, 1955, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_17 :
    ltS24_boxOk 14 ⟨1955, 1959, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_18 :
    ltS24_boxOk 14 ⟨1959, 1963, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_19 :
    ltS24_boxOk 14 ⟨1963, 1967, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_20 :
    ltS24_boxOk 14 ⟨1967, 1971, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_21 :
    ltS24_boxOk 14 ⟨1971, 1975, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_22 :
    ltS24_boxOk 14 ⟨1975, 1979, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_23 :
    ltS24_boxOk 14 ⟨1979, 1983, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_24 :
    ltS24_boxOk 14 ⟨1983, 1987, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_25 :
    ltS24_boxOk 14 ⟨1987, 1991, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_26 :
    ltS24_boxOk 14 ⟨1991, 1995, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_27 :
    ltS24_boxOk 14 ⟨1995, 1999, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_28 :
    ltS24_boxOk 14 ⟨1999, 2003, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_29 :
    ltS24_boxOk 14 ⟨2003, 2007, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_30 :
    ltS24_boxOk 14 ⟨2007, 2011, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_31 :
    ltS24_boxOk 14 ⟨2011, 2015, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_32 :
    ltS24_boxOk 14 ⟨2015, 2019, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_33 :
    ltS24_boxOk 14 ⟨2019, 2023, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_34 :
    ltS24_boxOk 14 ⟨2023, 2027, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_35 :
    ltS24_boxOk 14 ⟨2027, 2031, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_36 :
    ltS24_boxOk 14 ⟨2031, 2035, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_37 :
    ltS24_boxOk 14 ⟨2035, 2039, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_38 :
    ltS24_boxOk 14 ⟨2039, 2043, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_39 :
    ltS24_boxOk 14 ⟨2043, 2047, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_40 :
    ltS24_boxOk 14 ⟨2047, 2051, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_41 :
    ltS24_boxOk 14 ⟨2051, 2055, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_42 :
    ltS24_boxOk 14 ⟨2055, 2059, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_43 :
    ltS24_boxOk 14 ⟨2059, 2063, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_44 :
    ltS24_boxOk 14 ⟨2063, 2067, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_45 :
    ltS24_boxOk 14 ⟨2067, 2071, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_46 :
    ltS24_boxOk 14 ⟨2071, 2075, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_47 :
    ltS24_boxOk 14 ⟨2075, 2079, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_48 :
    ltS24_boxOk 14 ⟨2079, 2083, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_49 :
    ltS24_boxOk 14 ⟨2083, 2087, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_50 :
    ltS24_boxOk 14 ⟨2087, 2091, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_51 :
    ltS24_boxOk 14 ⟨2091, 2095, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_52 :
    ltS24_boxOk 14 ⟨2095, 2099, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_53 :
    ltS24_boxOk 14 ⟨2099, 2103, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_54 :
    ltS24_boxOk 14 ⟨2103, 2111, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_55 :
    ltS24_boxOk 14 ⟨2111, 2119, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_56 :
    ltS24_boxOk 14 ⟨2119, 2127, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_57 :
    ltS24_boxOk 14 ⟨2127, 2135, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_58 :
    ltS24_boxOk 14 ⟨2135, 2143, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_59 :
    ltS24_boxOk 14 ⟨2143, 2151, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_60 :
    ltS24_boxOk 14 ⟨2151, 2159, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_61 :
    ltS24_boxOk 14 ⟨2159, 2167, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_62 :
    ltS24_boxOk 14 ⟨2167, 2175, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_63 :
    ltS24_boxOk 14 ⟨2175, 2183, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_64 :
    ltS24_boxOk 14 ⟨2183, 2191, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_65 :
    ltS24_boxOk 14 ⟨2191, 2199, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_66 :
    ltS24_boxOk 14 ⟨2199, 2207, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_67 :
    ltS24_boxOk 14 ⟨2207, 2215, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_68 :
    ltS24_boxOk 14 ⟨2215, 2223, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_69 :
    ltS24_boxOk 14 ⟨2223, 2231, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_70 :
    ltS24_boxOk 14 ⟨2231, 2239, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_71 :
    ltS24_boxOk 14 ⟨2239, 2247, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_72 :
    ltS24_boxOk 14 ⟨2247, 2255, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_73 :
    ltS24_boxOk 14 ⟨2255, 2263, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_74 :
    ltS24_boxOk 14 ⟨2263, 2271, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_75 :
    ltS24_boxOk 14 ⟨2271, 2279, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_76 :
    ltS24_boxOk 14 ⟨2279, 2287, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_77 :
    ltS24_boxOk 14 ⟨2287, 2295, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_78 :
    ltS24_boxOk 14 ⟨2295, 2303, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_79 :
    ltS24_boxOk 14 ⟨2303, 2311, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_80 :
    ltS24_boxOk 14 ⟨2311, 2319, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_81 :
    ltS24_boxOk 14 ⟨2319, 2327, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_82 :
    ltS24_boxOk 14 ⟨2327, 2335, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_83 :
    ltS24_boxOk 14 ⟨2335, 2343, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_84 :
    ltS24_boxOk 14 ⟨2343, 2351, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_85 :
    ltS24_boxOk 14 ⟨2351, 2359, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_86 :
    ltS24_boxOk 14 ⟨2359, 2367, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_87 :
    ltS24_boxOk 14 ⟨2367, 2375, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_88 :
    ltS24_boxOk 14 ⟨2375, 2383, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_89 :
    ltS24_boxOk 14 ⟨2383, 2391, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_90 :
    ltS24_boxOk 14 ⟨2391, 2399, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_91 :
    ltS24_boxOk 14 ⟨2399, 2415, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_92 :
    ltS24_boxOk 14 ⟨2415, 2431, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_93 :
    ltS24_boxOk 14 ⟨2431, 2447, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_94 :
    ltS24_boxOk 14 ⟨2447, 2463, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_95 :
    ltS24_boxOk 14 ⟨2463, 2479, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_96 :
    ltS24_boxOk 14 ⟨2479, 2495, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_97 :
    ltS24_boxOk 14 ⟨2495, 2511, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_98 :
    ltS24_boxOk 14 ⟨2511, 2527, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_99 :
    ltS24_boxOk 14 ⟨2527, 2543, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_100 :
    ltS24_boxOk 14 ⟨2543, 2559, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_101 :
    ltS24_boxOk 14 ⟨2559, 2575, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_102 :
    ltS24_boxOk 14 ⟨2575, 2591, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_103 :
    ltS24_boxOk 14 ⟨2591, 2607, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_104 :
    ltS24_boxOk 14 ⟨2607, 2623, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_105 :
    ltS24_boxOk 14 ⟨2623, 2639, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_106 :
    ltS24_boxOk 14 ⟨2639, 2655, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_107 :
    ltS24_boxOk 14 ⟨2655, 2671, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_108 :
    ltS24_boxOk 14 ⟨2671, 2687, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_109 :
    ltS24_boxOk 14 ⟨2687, 2703, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_110 :
    ltS24_boxOk 14 ⟨2703, 2719, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_111 :
    ltS24_boxOk 14 ⟨2719, 2735, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_112 :
    ltS24_boxOk 14 ⟨2735, 2751, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_113 :
    ltS24_boxOk 14 ⟨2751, 2767, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_114 :
    ltS24_boxOk 14 ⟨2767, 2783, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_115 :
    ltS24_boxOk 14 ⟨2783, 2799, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_116 :
    ltS24_boxOk 14 ⟨2799, 2815, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_117 :
    ltS24_boxOk 14 ⟨2815, 2831, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_118 :
    ltS24_boxOk 14 ⟨2831, 2847, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_119 :
    ltS24_boxOk 14 ⟨2847, 2879, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_120 :
    ltS24_boxOk 14 ⟨2879, 2911, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_121 :
    ltS24_boxOk 14 ⟨2911, 2943, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_122 :
    ltS24_boxOk 14 ⟨2943, 2975, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_123 :
    ltS24_boxOk 14 ⟨2975, 3007, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_124 :
    ltS24_boxOk 14 ⟨3007, 3039, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_125 :
    ltS24_boxOk 14 ⟨3039, 3071, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_126 :
    ltS24_boxOk 14 ⟨3071, 3103, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_127 :
    ltS24_boxOk 14 ⟨3103, 3135, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_128 :
    ltS24_boxOk 14 ⟨3135, 3167, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_129 :
    ltS24_boxOk 14 ⟨3167, 3199, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_130 :
    ltS24_boxOk 14 ⟨3199, 3231, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_131 :
    ltS24_boxOk 14 ⟨3231, 3263, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_132 :
    ltS24_boxOk 14 ⟨3263, 3295, 128, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_133 :
    ltS24_boxOk 14 ⟨3295, 3327, 128, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_134 :
    ltS24_boxOk 14 ⟨3327, 3359, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_135 :
    ltS24_boxOk 14 ⟨3359, 3391, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_136 :
    ltS24_boxOk 14 ⟨3391, 3423, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_137 :
    ltS24_boxOk 14 ⟨3423, 3455, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_138 :
    ltS24_boxOk 14 ⟨3455, 3487, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_139 :
    ltS24_boxOk 14 ⟨3487, 3519, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_140 :
    ltS24_boxOk 14 ⟨3519, 3551, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_141 :
    ltS24_boxOk 14 ⟨3551, 3583, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_142 :
    ltS24_boxOk 14 ⟨3583, 3647, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_143 :
    ltS24_boxOk 14 ⟨3647, 3711, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_144 :
    ltS24_boxOk 14 ⟨3711, 3775, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_145 :
    ltS24_boxOk 14 ⟨3775, 3839, 128, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_146 :
    ltS24_boxOk 14 ⟨3839, 3903, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_147 :
    ltS24_boxOk 14 ⟨3903, 3967, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_148 :
    ltS24_boxOk 14 ⟨3967, 4031, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_149 :
    ltS24_boxOk 14 ⟨4031, 4095, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_150 :
    ltS24_boxOk 14 ⟨4095, 4159, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_151 :
    ltS24_boxOk 14 ⟨4159, 4223, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_152 :
    ltS24_boxOk 14 ⟨4223, 4287, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_153 :
    ltS24_boxOk 14 ⟨4287, 4351, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_154 :
    ltS24_boxOk 14 ⟨4351, 4415, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_155 :
    ltS24_boxOk 14 ⟨4415, 4479, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_156 :
    ltS24_boxOk 14 ⟨4479, 4543, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_157 :
    ltS24_boxOk 14 ⟨4543, 4607, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_158 :
    ltS24_boxOk 14 ⟨4607, 4671, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_159 :
    ltS24_boxOk 14 ⟨4671, 4735, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_160 :
    ltS24_boxOk 14 ⟨4735, 4799, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_161 :
    ltS24_boxOk 14 ⟨4799, 4863, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_162 :
    ltS24_boxOk 14 ⟨4863, 4927, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_163 :
    ltS24_boxOk 14 ⟨4927, 5055, 128, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_164 :
    ltS24_boxOk 14 ⟨5055, 5183, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_165 :
    ltS24_boxOk 14 ⟨5183, 5311, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_166 :
    ltS24_boxOk 14 ⟨5311, 5439, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_167 :
    ltS24_boxOk 14 ⟨5439, 5567, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_168 :
    ltS24_boxOk 14 ⟨5567, 5695, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_169 :
    ltS24_boxOk 14 ⟨5695, 5823, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_170 :
    ltS24_boxOk 14 ⟨5823, 5951, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_171 :
    ltS24_boxOk 14 ⟨5951, 6079, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_172 :
    ltS24_boxOk 14 ⟨6079, 6207, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_173 :
    ltS24_boxOk 14 ⟨6207, 6335, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_174 :
    ltS24_boxOk 14 ⟨6335, 6463, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_175 :
    ltS24_boxOk 14 ⟨6463, 6591, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_176 :
    ltS24_boxOk 14 ⟨6591, 6719, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_177 :
    ltS24_boxOk 14 ⟨6719, 6847, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_178 :
    ltS24_boxOk 14 ⟨6847, 6975, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_179 :
    ltS24_boxOk 14 ⟨6975, 7103, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_180 :
    ltS24_boxOk 14 ⟨7103, 7231, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_181 :
    ltS24_boxOk 14 ⟨7231, 7359, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_182 :
    ltS24_boxOk 14 ⟨7359, 7487, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_183 :
    ltS24_boxOk 14 ⟨7487, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp14_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      14 60 1
      2151 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      14 60 1
      15 1 (ltS24_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_59 <|
  hr
private theorem ltS24_sp14_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      14 60 1
      2879 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      14 60 1
      2151 128 (ltS24_sp14_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_119 <|
  hr
private theorem ltS24_sp14_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      14 60 1
      7103 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      14 60 1
      2879 128 (ltS24_sp14_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_179 <|
  hr
private theorem ltS24_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      14 60 1
      7103 128 ltS24_sp14_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp14_183 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS24_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      14 60 1
      15 1 ltS24_sp14_boxes = true :=
  ltS24_sp14_ok_s0 <|
  ltS24_sp14_ok_s1 <|
  ltS24_sp14_ok_s2 <|
  ltS24_sp14_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
