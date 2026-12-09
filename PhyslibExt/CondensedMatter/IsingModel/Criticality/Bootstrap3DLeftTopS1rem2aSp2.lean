/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2aCore

/-!
# Single Spin Chunk 2 for `[0.502625, 0.5028125] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS1rem2a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2a_sp6_0 :
    ltS1rem2a_boxOk 6 ⟨1792, 1793, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_1 :
    ltS1rem2a_boxOk 6 ⟨1793, 1795, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_2 :
    ltS1rem2a_boxOk 6 ⟨1795, 1799, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_3 :
    ltS1rem2a_boxOk 6 ⟨1799, 1803, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_4 :
    ltS1rem2a_boxOk 6 ⟨1803, 1807, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_5 :
    ltS1rem2a_boxOk 6 ⟨1807, 1815, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_6 :
    ltS1rem2a_boxOk 6 ⟨1815, 1823, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_7 :
    ltS1rem2a_boxOk 6 ⟨1823, 1831, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_8 :
    ltS1rem2a_boxOk 6 ⟨1831, 1839, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_9 :
    ltS1rem2a_boxOk 6 ⟨1839, 1847, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_10 :
    ltS1rem2a_boxOk 6 ⟨1847, 1855, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_11 :
    ltS1rem2a_boxOk 6 ⟨1855, 1863, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_12 :
    ltS1rem2a_boxOk 6 ⟨1863, 1871, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_13 :
    ltS1rem2a_boxOk 6 ⟨1871, 1879, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_14 :
    ltS1rem2a_boxOk 6 ⟨1879, 1887, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_15 :
    ltS1rem2a_boxOk 6 ⟨1887, 1895, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_16 :
    ltS1rem2a_boxOk 6 ⟨1895, 1903, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_17 :
    ltS1rem2a_boxOk 6 ⟨1903, 1911, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_18 :
    ltS1rem2a_boxOk 6 ⟨1911, 1919, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_19 :
    ltS1rem2a_boxOk 6 ⟨1919, 1927, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_20 :
    ltS1rem2a_boxOk 6 ⟨1927, 1935, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_21 :
    ltS1rem2a_boxOk 6 ⟨1935, 1943, 256, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_22 :
    ltS1rem2a_boxOk 6 ⟨1943, 1951, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_23 :
    ltS1rem2a_boxOk 6 ⟨1951, 1959, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_24 :
    ltS1rem2a_boxOk 6 ⟨1959, 1967, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_25 :
    ltS1rem2a_boxOk 6 ⟨1967, 1975, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_26 :
    ltS1rem2a_boxOk 6 ⟨1975, 1983, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_27 :
    ltS1rem2a_boxOk 6 ⟨1983, 1991, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_28 :
    ltS1rem2a_boxOk 6 ⟨1991, 1999, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_29 :
    ltS1rem2a_boxOk 6 ⟨1999, 2007, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_30 :
    ltS1rem2a_boxOk 6 ⟨2007, 2015, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_31 :
    ltS1rem2a_boxOk 6 ⟨2015, 2023, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_32 :
    ltS1rem2a_boxOk 6 ⟨2023, 2031, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_33 :
    ltS1rem2a_boxOk 6 ⟨2031, 2039, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_34 :
    ltS1rem2a_boxOk 6 ⟨2039, 2047, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_35 :
    ltS1rem2a_boxOk 6 ⟨2047, 2055, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_36 :
    ltS1rem2a_boxOk 6 ⟨2055, 2063, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_37 :
    ltS1rem2a_boxOk 6 ⟨2063, 2071, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_38 :
    ltS1rem2a_boxOk 6 ⟨2071, 2079, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_39 :
    ltS1rem2a_boxOk 6 ⟨2079, 2087, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_40 :
    ltS1rem2a_boxOk 6 ⟨2087, 2095, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_41 :
    ltS1rem2a_boxOk 6 ⟨2095, 2103, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_42 :
    ltS1rem2a_boxOk 6 ⟨2103, 2111, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_43 :
    ltS1rem2a_boxOk 6 ⟨2111, 2119, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_44 :
    ltS1rem2a_boxOk 6 ⟨2119, 2127, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_45 :
    ltS1rem2a_boxOk 6 ⟨2127, 2135, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_46 :
    ltS1rem2a_boxOk 6 ⟨2135, 2143, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_47 :
    ltS1rem2a_boxOk 6 ⟨2143, 2151, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_48 :
    ltS1rem2a_boxOk 6 ⟨2151, 2159, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_49 :
    ltS1rem2a_boxOk 6 ⟨2159, 2167, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_50 :
    ltS1rem2a_boxOk 6 ⟨2167, 2175, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_51 :
    ltS1rem2a_boxOk 6 ⟨2175, 2183, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_52 :
    ltS1rem2a_boxOk 6 ⟨2183, 2191, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_53 :
    ltS1rem2a_boxOk 6 ⟨2191, 2207, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_54 :
    ltS1rem2a_boxOk 6 ⟨2207, 2223, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_55 :
    ltS1rem2a_boxOk 6 ⟨2223, 2239, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_56 :
    ltS1rem2a_boxOk 6 ⟨2239, 2255, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_57 :
    ltS1rem2a_boxOk 6 ⟨2255, 2271, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_58 :
    ltS1rem2a_boxOk 6 ⟨2271, 2287, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_59 :
    ltS1rem2a_boxOk 6 ⟨2287, 2303, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_60 :
    ltS1rem2a_boxOk 6 ⟨2303, 2319, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_61 :
    ltS1rem2a_boxOk 6 ⟨2319, 2335, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_62 :
    ltS1rem2a_boxOk 6 ⟨2335, 2351, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_63 :
    ltS1rem2a_boxOk 6 ⟨2351, 2367, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_64 :
    ltS1rem2a_boxOk 6 ⟨2367, 2383, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_65 :
    ltS1rem2a_boxOk 6 ⟨2383, 2399, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_66 :
    ltS1rem2a_boxOk 6 ⟨2399, 2415, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_67 :
    ltS1rem2a_boxOk 6 ⟨2415, 2431, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_68 :
    ltS1rem2a_boxOk 6 ⟨2431, 2463, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_69 :
    ltS1rem2a_boxOk 6 ⟨2463, 2495, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_70 :
    ltS1rem2a_boxOk 6 ⟨2495, 2527, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_71 :
    ltS1rem2a_boxOk 6 ⟨2527, 2559, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_72 :
    ltS1rem2a_boxOk 6 ⟨2559, 2591, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_73 :
    ltS1rem2a_boxOk 6 ⟨2591, 2623, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_74 :
    ltS1rem2a_boxOk 6 ⟨2623, 2655, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_75 :
    ltS1rem2a_boxOk 6 ⟨2655, 2687, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_76 :
    ltS1rem2a_boxOk 6 ⟨2687, 2719, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_77 :
    ltS1rem2a_boxOk 6 ⟨2719, 2751, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_78 :
    ltS1rem2a_boxOk 6 ⟨2751, 2783, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_79 :
    ltS1rem2a_boxOk 6 ⟨2783, 2815, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_80 :
    ltS1rem2a_boxOk 6 ⟨2815, 2847, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_81 :
    ltS1rem2a_boxOk 6 ⟨2847, 2879, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_82 :
    ltS1rem2a_boxOk 6 ⟨2879, 2911, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_83 :
    ltS1rem2a_boxOk 6 ⟨2911, 2943, 256, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_84 :
    ltS1rem2a_boxOk 6 ⟨2943, 3007, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_85 :
    ltS1rem2a_boxOk 6 ⟨3007, 3071, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_86 :
    ltS1rem2a_boxOk 6 ⟨3071, 3135, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_87 :
    ltS1rem2a_boxOk 6 ⟨3135, 3199, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_88 :
    ltS1rem2a_boxOk 6 ⟨3199, 3263, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_89 :
    ltS1rem2a_boxOk 6 ⟨3263, 3327, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_90 :
    ltS1rem2a_boxOk 6 ⟨3327, 3391, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_91 :
    ltS1rem2a_boxOk 6 ⟨3391, 3455, 256, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_92 :
    ltS1rem2a_boxOk 6 ⟨3455, 3519, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_93 :
    ltS1rem2a_boxOk 6 ⟨3519, 3583, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_94 :
    ltS1rem2a_boxOk 6 ⟨3583, 3647, 256, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_95 :
    ltS1rem2a_boxOk 6 ⟨3647, 3711, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_96 :
    ltS1rem2a_boxOk 6 ⟨3711, 3775, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_97 :
    ltS1rem2a_boxOk 6 ⟨3775, 3839, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_98 :
    ltS1rem2a_boxOk 6 ⟨3839, 3967, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_99 :
    ltS1rem2a_boxOk 6 ⟨3967, 4095, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_100 :
    ltS1rem2a_boxOk 6 ⟨4095, 4223, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_101 :
    ltS1rem2a_boxOk 6 ⟨4223, 4351, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_102 :
    ltS1rem2a_boxOk 6 ⟨4351, 4479, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_103 :
    ltS1rem2a_boxOk 6 ⟨4479, 4607, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_104 :
    ltS1rem2a_boxOk 6 ⟨4607, 4735, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_105 :
    ltS1rem2a_boxOk 6 ⟨4735, 4863, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_106 :
    ltS1rem2a_boxOk 6 ⟨4863, 4991, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_107 :
    ltS1rem2a_boxOk 6 ⟨4991, 5119, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_108 :
    ltS1rem2a_boxOk 6 ⟨5119, 5247, 256, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_109 :
    ltS1rem2a_boxOk 6 ⟨5247, 5503, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_110 :
    ltS1rem2a_boxOk 6 ⟨5503, 5759, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_111 :
    ltS1rem2a_boxOk 6 ⟨5759, 6015, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_112 :
    ltS1rem2a_boxOk 6 ⟨6015, 6271, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_113 :
    ltS1rem2a_boxOk 6 ⟨6271, 6527, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_114 :
    ltS1rem2a_boxOk 6 ⟨6527, 6783, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_115 :
    ltS1rem2a_boxOk 6 ⟨6783, 7039, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_116 :
    ltS1rem2a_boxOk 6 ⟨7039, 7295, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_117 :
    ltS1rem2a_boxOk 6 ⟨7295, 7551, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_118 :
    ltS1rem2a_boxOk 6 ⟨7551, 7807, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_119 :
    ltS1rem2a_boxOk 6 ⟨7807, 8319, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_120 :
    ltS1rem2a_boxOk 6 ⟨8319, 8831, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_121 :
    ltS1rem2a_boxOk 6 ⟨8831, 9343, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_122 :
    ltS1rem2a_boxOk 6 ⟨9343, 9855, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_123 :
    ltS1rem2a_boxOk 6 ⟨9855, 10367, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_124 :
    ltS1rem2a_boxOk 6 ⟨10367, 10879, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_125 :
    ltS1rem2a_boxOk 6 ⟨10879, 11391, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_126 :
    ltS1rem2a_boxOk 6 ⟨11391, 11903, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_127 :
    ltS1rem2a_boxOk 6 ⟨11903, 12415, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_128 :
    ltS1rem2a_boxOk 6 ⟨12415, 13439, 256, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_129 :
    ltS1rem2a_boxOk 6 ⟨26878, 28799, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_130 :
    ltS1rem2a_boxOk 6 ⟨28799, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      6 60 1
      2303 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      6 60 1
      7 1 (ltS1rem2a_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_59 <|
  hr
private theorem ltS1rem2a_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      6 60 1
      8319 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      6 60 1
      2303 256 (ltS1rem2a_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_119 <|
  hr
private theorem ltS1rem2a_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      6 60 1
      8319 256 ltS1rem2a_sp6_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp6_130 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem2a_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      6 60 1
      7 1 ltS1rem2a_sp6_boxes = true :=
  ltS1rem2a_sp6_ok_s0 <|
  ltS1rem2a_sp6_ok_s1 <|
  ltS1rem2a_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
