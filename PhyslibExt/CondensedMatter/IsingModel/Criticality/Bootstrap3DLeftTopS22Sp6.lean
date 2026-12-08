/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS22Core

/-!
# Single Spin Chunk 6 for `[0.5040, 0.5044] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `ltS22` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS22_sp14_0 :
    ltS22_boxOk 14 ⟨1920, 1921, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_1 :
    ltS22_boxOk 14 ⟨1921, 1922, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_2 :
    ltS22_boxOk 14 ⟨1922, 1923, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_3 :
    ltS22_boxOk 14 ⟨1923, 1925, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_4 :
    ltS22_boxOk 14 ⟨1925, 1927, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_5 :
    ltS22_boxOk 14 ⟨1927, 1929, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_6 :
    ltS22_boxOk 14 ⟨1929, 1931, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_7 :
    ltS22_boxOk 14 ⟨1931, 1933, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_8 :
    ltS22_boxOk 14 ⟨1933, 1935, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_9 :
    ltS22_boxOk 14 ⟨1935, 1937, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_10 :
    ltS22_boxOk 14 ⟨1937, 1939, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_11 :
    ltS22_boxOk 14 ⟨1939, 1941, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_12 :
    ltS22_boxOk 14 ⟨1941, 1943, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_13 :
    ltS22_boxOk 14 ⟨1943, 1945, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_14 :
    ltS22_boxOk 14 ⟨1945, 1947, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_15 :
    ltS22_boxOk 14 ⟨1947, 1951, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_16 :
    ltS22_boxOk 14 ⟨1951, 1955, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_17 :
    ltS22_boxOk 14 ⟨1955, 1959, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_18 :
    ltS22_boxOk 14 ⟨1959, 1963, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_19 :
    ltS22_boxOk 14 ⟨1963, 1967, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_20 :
    ltS22_boxOk 14 ⟨1967, 1971, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_21 :
    ltS22_boxOk 14 ⟨1971, 1975, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_22 :
    ltS22_boxOk 14 ⟨1975, 1979, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_23 :
    ltS22_boxOk 14 ⟨1979, 1983, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_24 :
    ltS22_boxOk 14 ⟨1983, 1987, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_25 :
    ltS22_boxOk 14 ⟨1987, 1991, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_26 :
    ltS22_boxOk 14 ⟨1991, 1995, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_27 :
    ltS22_boxOk 14 ⟨1995, 1999, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_28 :
    ltS22_boxOk 14 ⟨1999, 2003, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_29 :
    ltS22_boxOk 14 ⟨2003, 2007, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_30 :
    ltS22_boxOk 14 ⟨2007, 2011, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_31 :
    ltS22_boxOk 14 ⟨2011, 2015, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_32 :
    ltS22_boxOk 14 ⟨2015, 2019, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_33 :
    ltS22_boxOk 14 ⟨2019, 2023, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_34 :
    ltS22_boxOk 14 ⟨2023, 2027, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_35 :
    ltS22_boxOk 14 ⟨2027, 2031, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_36 :
    ltS22_boxOk 14 ⟨2031, 2035, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_37 :
    ltS22_boxOk 14 ⟨2035, 2039, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_38 :
    ltS22_boxOk 14 ⟨2039, 2043, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_39 :
    ltS22_boxOk 14 ⟨2043, 2047, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_40 :
    ltS22_boxOk 14 ⟨2047, 2051, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_41 :
    ltS22_boxOk 14 ⟨2051, 2055, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_42 :
    ltS22_boxOk 14 ⟨2055, 2059, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_43 :
    ltS22_boxOk 14 ⟨2059, 2063, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_44 :
    ltS22_boxOk 14 ⟨2063, 2067, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_45 :
    ltS22_boxOk 14 ⟨2067, 2071, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_46 :
    ltS22_boxOk 14 ⟨2071, 2075, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_47 :
    ltS22_boxOk 14 ⟨2075, 2079, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_48 :
    ltS22_boxOk 14 ⟨2079, 2083, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_49 :
    ltS22_boxOk 14 ⟨2083, 2087, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_50 :
    ltS22_boxOk 14 ⟨2087, 2091, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_51 :
    ltS22_boxOk 14 ⟨2091, 2095, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_52 :
    ltS22_boxOk 14 ⟨2095, 2099, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_53 :
    ltS22_boxOk 14 ⟨2099, 2107, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_54 :
    ltS22_boxOk 14 ⟨2107, 2115, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_55 :
    ltS22_boxOk 14 ⟨2115, 2123, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_56 :
    ltS22_boxOk 14 ⟨2123, 2131, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_57 :
    ltS22_boxOk 14 ⟨2131, 2139, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_58 :
    ltS22_boxOk 14 ⟨2139, 2147, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_59 :
    ltS22_boxOk 14 ⟨2147, 2155, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_60 :
    ltS22_boxOk 14 ⟨2155, 2163, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_61 :
    ltS22_boxOk 14 ⟨2163, 2171, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_62 :
    ltS22_boxOk 14 ⟨2171, 2179, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_63 :
    ltS22_boxOk 14 ⟨2179, 2187, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_64 :
    ltS22_boxOk 14 ⟨2187, 2195, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_65 :
    ltS22_boxOk 14 ⟨2195, 2203, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_66 :
    ltS22_boxOk 14 ⟨2203, 2211, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_67 :
    ltS22_boxOk 14 ⟨2211, 2219, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_68 :
    ltS22_boxOk 14 ⟨2219, 2227, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_69 :
    ltS22_boxOk 14 ⟨2227, 2235, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_70 :
    ltS22_boxOk 14 ⟨2235, 2243, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_71 :
    ltS22_boxOk 14 ⟨2243, 2251, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_72 :
    ltS22_boxOk 14 ⟨2251, 2259, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_73 :
    ltS22_boxOk 14 ⟨2259, 2267, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_74 :
    ltS22_boxOk 14 ⟨2267, 2275, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_75 :
    ltS22_boxOk 14 ⟨2275, 2283, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_76 :
    ltS22_boxOk 14 ⟨2283, 2291, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_77 :
    ltS22_boxOk 14 ⟨2291, 2299, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_78 :
    ltS22_boxOk 14 ⟨2299, 2307, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_79 :
    ltS22_boxOk 14 ⟨2307, 2315, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_80 :
    ltS22_boxOk 14 ⟨2315, 2323, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_81 :
    ltS22_boxOk 14 ⟨2323, 2331, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_82 :
    ltS22_boxOk 14 ⟨2331, 2339, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_83 :
    ltS22_boxOk 14 ⟨2339, 2347, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_84 :
    ltS22_boxOk 14 ⟨2347, 2355, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_85 :
    ltS22_boxOk 14 ⟨2355, 2363, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_86 :
    ltS22_boxOk 14 ⟨2363, 2371, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_87 :
    ltS22_boxOk 14 ⟨2371, 2379, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_88 :
    ltS22_boxOk 14 ⟨2379, 2387, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_89 :
    ltS22_boxOk 14 ⟨2387, 2395, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_90 :
    ltS22_boxOk 14 ⟨2395, 2411, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_91 :
    ltS22_boxOk 14 ⟨2411, 2427, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_92 :
    ltS22_boxOk 14 ⟨2427, 2443, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_93 :
    ltS22_boxOk 14 ⟨2443, 2459, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_94 :
    ltS22_boxOk 14 ⟨2459, 2475, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_95 :
    ltS22_boxOk 14 ⟨2475, 2491, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_96 :
    ltS22_boxOk 14 ⟨2491, 2507, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_97 :
    ltS22_boxOk 14 ⟨2507, 2523, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_98 :
    ltS22_boxOk 14 ⟨2523, 2539, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_99 :
    ltS22_boxOk 14 ⟨2539, 2555, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_100 :
    ltS22_boxOk 14 ⟨2555, 2571, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_101 :
    ltS22_boxOk 14 ⟨2571, 2587, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_102 :
    ltS22_boxOk 14 ⟨2587, 2603, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_103 :
    ltS22_boxOk 14 ⟨2603, 2619, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_104 :
    ltS22_boxOk 14 ⟨2619, 2635, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_105 :
    ltS22_boxOk 14 ⟨2635, 2651, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_106 :
    ltS22_boxOk 14 ⟨2651, 2667, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_107 :
    ltS22_boxOk 14 ⟨2667, 2683, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_108 :
    ltS22_boxOk 14 ⟨2683, 2699, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_109 :
    ltS22_boxOk 14 ⟨2699, 2715, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_110 :
    ltS22_boxOk 14 ⟨2715, 2731, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_111 :
    ltS22_boxOk 14 ⟨2731, 2747, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_112 :
    ltS22_boxOk 14 ⟨2747, 2763, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_113 :
    ltS22_boxOk 14 ⟨2763, 2779, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_114 :
    ltS22_boxOk 14 ⟨2779, 2795, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_115 :
    ltS22_boxOk 14 ⟨2795, 2811, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_116 :
    ltS22_boxOk 14 ⟨2811, 2827, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_117 :
    ltS22_boxOk 14 ⟨2827, 2843, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_118 :
    ltS22_boxOk 14 ⟨2843, 2875, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_119 :
    ltS22_boxOk 14 ⟨2875, 2907, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_120 :
    ltS22_boxOk 14 ⟨2907, 2939, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_121 :
    ltS22_boxOk 14 ⟨2939, 2971, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_122 :
    ltS22_boxOk 14 ⟨2971, 3003, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_123 :
    ltS22_boxOk 14 ⟨3003, 3035, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_124 :
    ltS22_boxOk 14 ⟨3035, 3067, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_125 :
    ltS22_boxOk 14 ⟨3067, 3099, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_126 :
    ltS22_boxOk 14 ⟨3099, 3131, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_127 :
    ltS22_boxOk 14 ⟨3131, 3163, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_128 :
    ltS22_boxOk 14 ⟨3163, 3195, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_129 :
    ltS22_boxOk 14 ⟨3195, 3227, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_130 :
    ltS22_boxOk 14 ⟨3227, 3259, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_131 :
    ltS22_boxOk 14 ⟨3259, 3291, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_132 :
    ltS22_boxOk 14 ⟨3291, 3323, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_133 :
    ltS22_boxOk 14 ⟨3323, 3355, 128, 18, 6, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_134 :
    ltS22_boxOk 14 ⟨3355, 3387, 128, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_135 :
    ltS22_boxOk 14 ⟨3387, 3419, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_136 :
    ltS22_boxOk 14 ⟨3419, 3451, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_137 :
    ltS22_boxOk 14 ⟨3451, 3483, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_138 :
    ltS22_boxOk 14 ⟨3483, 3515, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_139 :
    ltS22_boxOk 14 ⟨3515, 3547, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_140 :
    ltS22_boxOk 14 ⟨3547, 3579, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_141 :
    ltS22_boxOk 14 ⟨3579, 3643, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_142 :
    ltS22_boxOk 14 ⟨3643, 3707, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_143 :
    ltS22_boxOk 14 ⟨3707, 3771, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_144 :
    ltS22_boxOk 14 ⟨3771, 3835, 128, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_145 :
    ltS22_boxOk 14 ⟨3835, 3899, 128, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_146 :
    ltS22_boxOk 14 ⟨3899, 3963, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_147 :
    ltS22_boxOk 14 ⟨3963, 4027, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_148 :
    ltS22_boxOk 14 ⟨4027, 4091, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_149 :
    ltS22_boxOk 14 ⟨4091, 4155, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_150 :
    ltS22_boxOk 14 ⟨4155, 4219, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_151 :
    ltS22_boxOk 14 ⟨4219, 4283, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_152 :
    ltS22_boxOk 14 ⟨4283, 4347, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_153 :
    ltS22_boxOk 14 ⟨4347, 4411, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_154 :
    ltS22_boxOk 14 ⟨4411, 4475, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_155 :
    ltS22_boxOk 14 ⟨4475, 4539, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_156 :
    ltS22_boxOk 14 ⟨4539, 4603, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_157 :
    ltS22_boxOk 14 ⟨4603, 4667, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_158 :
    ltS22_boxOk 14 ⟨4667, 4731, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_159 :
    ltS22_boxOk 14 ⟨4731, 4795, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_160 :
    ltS22_boxOk 14 ⟨4795, 4859, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_161 :
    ltS22_boxOk 14 ⟨4859, 4923, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_162 :
    ltS22_boxOk 14 ⟨4923, 5051, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_163 :
    ltS22_boxOk 14 ⟨5051, 5179, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_164 :
    ltS22_boxOk 14 ⟨5179, 5307, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_165 :
    ltS22_boxOk 14 ⟨5307, 5435, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_166 :
    ltS22_boxOk 14 ⟨5435, 5563, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_167 :
    ltS22_boxOk 14 ⟨5563, 5691, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_168 :
    ltS22_boxOk 14 ⟨5691, 5819, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_169 :
    ltS22_boxOk 14 ⟨5819, 5947, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_170 :
    ltS22_boxOk 14 ⟨5947, 6075, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_171 :
    ltS22_boxOk 14 ⟨6075, 6203, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_172 :
    ltS22_boxOk 14 ⟨6203, 6331, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_173 :
    ltS22_boxOk 14 ⟨6331, 6459, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_174 :
    ltS22_boxOk 14 ⟨6459, 6587, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_175 :
    ltS22_boxOk 14 ⟨6587, 6715, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_176 :
    ltS22_boxOk 14 ⟨6715, 6843, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_177 :
    ltS22_boxOk 14 ⟨6843, 6971, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_178 :
    ltS22_boxOk 14 ⟨6971, 7099, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_179 :
    ltS22_boxOk 14 ⟨7099, 7227, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_180 :
    ltS22_boxOk 14 ⟨7227, 7355, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_181 :
    ltS22_boxOk 14 ⟨7355, 7483, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_182 :
    ltS22_boxOk 14 ⟨7483, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp14_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      14 60 1
      2155 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      14 60 1
      15 1 (ltS22_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_59 <|
  hr
private theorem ltS22_sp14_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      14 60 1
      2907 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      14 60 1
      2155 128 (ltS22_sp14_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_119 <|
  hr
private theorem ltS22_sp14_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      14 60 1
      7227 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      14 60 1
      2907 128 (ltS22_sp14_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_179 <|
  hr
private theorem ltS22_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      14 60 1
      7227 128 ltS22_sp14_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp14_182 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS22_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      14 60 1
      15 1 ltS22_sp14_boxes = true :=
  ltS22_sp14_ok_s0 <|
  ltS22_sp14_ok_s1 <|
  ltS22_sp14_ok_s2 <|
  ltS22_sp14_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
