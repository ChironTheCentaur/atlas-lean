/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababaCore

/-!
# Mixed Even Chunk 3 for `[0.51805,0.5184]x[1.32,1.320625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b4_00ababa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababa_ev6_0 :
    b4_00ababa_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_1 :
    b4_00ababa_evBoxOk 6 ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_2 :
    b4_00ababa_evBoxOk 6 ⟨1795, 1799, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_3 :
    b4_00ababa_evBoxOk 6 ⟨1799, 1807, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_4 :
    b4_00ababa_evBoxOk 6 ⟨1807, 1815, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_5 :
    b4_00ababa_evBoxOk 6 ⟨1815, 1823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_6 :
    b4_00ababa_evBoxOk 6 ⟨1823, 1831, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_7 :
    b4_00ababa_evBoxOk 6 ⟨1831, 1847, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_8 :
    b4_00ababa_evBoxOk 6 ⟨1847, 1863, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_9 :
    b4_00ababa_evBoxOk 6 ⟨1863, 1879, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_10 :
    b4_00ababa_evBoxOk 6 ⟨1879, 1895, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_11 :
    b4_00ababa_evBoxOk 6 ⟨1895, 1911, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_12 :
    b4_00ababa_evBoxOk 6 ⟨1911, 1927, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_13 :
    b4_00ababa_evBoxOk 6 ⟨1927, 1943, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_14 :
    b4_00ababa_evBoxOk 6 ⟨1943, 1959, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_15 :
    b4_00ababa_evBoxOk 6 ⟨1959, 1975, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_16 :
    b4_00ababa_evBoxOk 6 ⟨1975, 1991, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_17 :
    b4_00ababa_evBoxOk 6 ⟨1991, 2007, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_18 :
    b4_00ababa_evBoxOk 6 ⟨2007, 2023, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_19 :
    b4_00ababa_evBoxOk 6 ⟨2023, 2039, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_20 :
    b4_00ababa_evBoxOk 6 ⟨2039, 2055, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_21 :
    b4_00ababa_evBoxOk 6 ⟨2055, 2071, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_22 :
    b4_00ababa_evBoxOk 6 ⟨2071, 2087, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_23 :
    b4_00ababa_evBoxOk 6 ⟨2087, 2095, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_24 :
    b4_00ababa_evBoxOk 6 ⟨2095, 2103, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_25 :
    b4_00ababa_evBoxOk 6 ⟨2103, 2111, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_26 :
    b4_00ababa_evBoxOk 6 ⟨2111, 2119, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_27 :
    b4_00ababa_evBoxOk 6 ⟨2119, 2127, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_28 :
    b4_00ababa_evBoxOk 6 ⟨2127, 2135, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_29 :
    b4_00ababa_evBoxOk 6 ⟨2135, 2143, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_30 :
    b4_00ababa_evBoxOk 6 ⟨2143, 2151, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_31 :
    b4_00ababa_evBoxOk 6 ⟨2151, 2159, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_32 :
    b4_00ababa_evBoxOk 6 ⟨2159, 2167, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_33 :
    b4_00ababa_evBoxOk 6 ⟨2167, 2175, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_34 :
    b4_00ababa_evBoxOk 6 ⟨2175, 2183, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_35 :
    b4_00ababa_evBoxOk 6 ⟨2183, 2191, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_36 :
    b4_00ababa_evBoxOk 6 ⟨2191, 2199, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_37 :
    b4_00ababa_evBoxOk 6 ⟨2199, 2207, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_38 :
    b4_00ababa_evBoxOk 6 ⟨2207, 2215, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_39 :
    b4_00ababa_evBoxOk 6 ⟨2215, 2223, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_40 :
    b4_00ababa_evBoxOk 6 ⟨2223, 2231, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_41 :
    b4_00ababa_evBoxOk 6 ⟨2231, 2239, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_42 :
    b4_00ababa_evBoxOk 6 ⟨2239, 2247, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_43 :
    b4_00ababa_evBoxOk 6 ⟨2247, 2255, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_44 :
    b4_00ababa_evBoxOk 6 ⟨2255, 2263, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_45 :
    b4_00ababa_evBoxOk 6 ⟨2263, 2271, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_46 :
    b4_00ababa_evBoxOk 6 ⟨2271, 2279, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_47 :
    b4_00ababa_evBoxOk 6 ⟨2279, 2287, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_48 :
    b4_00ababa_evBoxOk 6 ⟨2287, 2295, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_49 :
    b4_00ababa_evBoxOk 6 ⟨2295, 2303, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_50 :
    b4_00ababa_evBoxOk 6 ⟨2303, 2311, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_51 :
    b4_00ababa_evBoxOk 6 ⟨2311, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_52 :
    b4_00ababa_evBoxOk 6 ⟨2319, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_53 :
    b4_00ababa_evBoxOk 6 ⟨2327, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_54 :
    b4_00ababa_evBoxOk 6 ⟨2335, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_55 :
    b4_00ababa_evBoxOk 6 ⟨2343, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_56 :
    b4_00ababa_evBoxOk 6 ⟨2351, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_57 :
    b4_00ababa_evBoxOk 6 ⟨2359, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_58 :
    b4_00ababa_evBoxOk 6 ⟨2367, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_59 :
    b4_00ababa_evBoxOk 6 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_60 :
    b4_00ababa_evBoxOk 6 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_61 :
    b4_00ababa_evBoxOk 6 ⟨2391, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_62 :
    b4_00ababa_evBoxOk 6 ⟨2399, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_63 :
    b4_00ababa_evBoxOk 6 ⟨2407, 2415, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_64 :
    b4_00ababa_evBoxOk 6 ⟨2415, 2423, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_65 :
    b4_00ababa_evBoxOk 6 ⟨2423, 2431, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_66 :
    b4_00ababa_evBoxOk 6 ⟨2431, 2439, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_67 :
    b4_00ababa_evBoxOk 6 ⟨2439, 2447, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_68 :
    b4_00ababa_evBoxOk 6 ⟨2447, 2455, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_69 :
    b4_00ababa_evBoxOk 6 ⟨2455, 2463, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_70 :
    b4_00ababa_evBoxOk 6 ⟨2463, 2471, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_71 :
    b4_00ababa_evBoxOk 6 ⟨2471, 2479, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_72 :
    b4_00ababa_evBoxOk 6 ⟨2479, 2487, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_73 :
    b4_00ababa_evBoxOk 6 ⟨2487, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_74 :
    b4_00ababa_evBoxOk 6 ⟨2495, 2503, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_75 :
    b4_00ababa_evBoxOk 6 ⟨2503, 2511, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_76 :
    b4_00ababa_evBoxOk 6 ⟨2511, 2519, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_77 :
    b4_00ababa_evBoxOk 6 ⟨2519, 2527, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_78 :
    b4_00ababa_evBoxOk 6 ⟨2527, 2535, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_79 :
    b4_00ababa_evBoxOk 6 ⟨2535, 2543, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_80 :
    b4_00ababa_evBoxOk 6 ⟨2543, 2551, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_81 :
    b4_00ababa_evBoxOk 6 ⟨2551, 2559, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_82 :
    b4_00ababa_evBoxOk 6 ⟨2559, 2567, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_83 :
    b4_00ababa_evBoxOk 6 ⟨2567, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_84 :
    b4_00ababa_evBoxOk 6 ⟨2575, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_85 :
    b4_00ababa_evBoxOk 6 ⟨2583, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_86 :
    b4_00ababa_evBoxOk 6 ⟨2591, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_87 :
    b4_00ababa_evBoxOk 6 ⟨2599, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_88 :
    b4_00ababa_evBoxOk 6 ⟨2607, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_89 :
    b4_00ababa_evBoxOk 6 ⟨2615, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_90 :
    b4_00ababa_evBoxOk 6 ⟨2623, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_91 :
    b4_00ababa_evBoxOk 6 ⟨2631, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_92 :
    b4_00ababa_evBoxOk 6 ⟨2639, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_93 :
    b4_00ababa_evBoxOk 6 ⟨2647, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_94 :
    b4_00ababa_evBoxOk 6 ⟨2655, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_95 :
    b4_00ababa_evBoxOk 6 ⟨2663, 2671, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_96 :
    b4_00ababa_evBoxOk 6 ⟨2671, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_97 :
    b4_00ababa_evBoxOk 6 ⟨2679, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_98 :
    b4_00ababa_evBoxOk 6 ⟨2687, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_99 :
    b4_00ababa_evBoxOk 6 ⟨2695, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_100 :
    b4_00ababa_evBoxOk 6 ⟨2703, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_101 :
    b4_00ababa_evBoxOk 6 ⟨2711, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_102 :
    b4_00ababa_evBoxOk 6 ⟨2719, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_103 :
    b4_00ababa_evBoxOk 6 ⟨2727, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_104 :
    b4_00ababa_evBoxOk 6 ⟨2735, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_105 :
    b4_00ababa_evBoxOk 6 ⟨2743, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_106 :
    b4_00ababa_evBoxOk 6 ⟨2751, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_107 :
    b4_00ababa_evBoxOk 6 ⟨2759, 2767, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_108 :
    b4_00ababa_evBoxOk 6 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_109 :
    b4_00ababa_evBoxOk 6 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_110 :
    b4_00ababa_evBoxOk 6 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_111 :
    b4_00ababa_evBoxOk 6 ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_112 :
    b4_00ababa_evBoxOk 6 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_113 :
    b4_00ababa_evBoxOk 6 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_114 :
    b4_00ababa_evBoxOk 6 ⟨2815, 2831, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_115 :
    b4_00ababa_evBoxOk 6 ⟨2831, 2847, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_116 :
    b4_00ababa_evBoxOk 6 ⟨2847, 2863, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_117 :
    b4_00ababa_evBoxOk 6 ⟨2863, 2879, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_118 :
    b4_00ababa_evBoxOk 6 ⟨2879, 2895, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_119 :
    b4_00ababa_evBoxOk 6 ⟨2895, 2911, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_120 :
    b4_00ababa_evBoxOk 6 ⟨2911, 2927, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_121 :
    b4_00ababa_evBoxOk 6 ⟨2927, 2943, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_122 :
    b4_00ababa_evBoxOk 6 ⟨2943, 2959, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_123 :
    b4_00ababa_evBoxOk 6 ⟨2959, 2975, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_124 :
    b4_00ababa_evBoxOk 6 ⟨2975, 2991, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_125 :
    b4_00ababa_evBoxOk 6 ⟨2991, 3007, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_126 :
    b4_00ababa_evBoxOk 6 ⟨3007, 3023, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_127 :
    b4_00ababa_evBoxOk 6 ⟨3023, 3055, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_128 :
    b4_00ababa_evBoxOk 6 ⟨3055, 3087, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_129 :
    b4_00ababa_evBoxOk 6 ⟨3087, 3119, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_130 :
    b4_00ababa_evBoxOk 6 ⟨3119, 3151, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_131 :
    b4_00ababa_evBoxOk 6 ⟨3151, 3183, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_132 :
    b4_00ababa_evBoxOk 6 ⟨3183, 3215, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_133 :
    b4_00ababa_evBoxOk 6 ⟨3215, 3247, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_134 :
    b4_00ababa_evBoxOk 6 ⟨3247, 3279, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_135 :
    b4_00ababa_evBoxOk 6 ⟨3279, 3311, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_136 :
    b4_00ababa_evBoxOk 6 ⟨3311, 3343, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_137 :
    b4_00ababa_evBoxOk 6 ⟨3343, 3375, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_138 :
    b4_00ababa_evBoxOk 6 ⟨3375, 3407, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_139 :
    b4_00ababa_evBoxOk 6 ⟨3407, 3471, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_140 :
    b4_00ababa_evBoxOk 6 ⟨3471, 3535, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_141 :
    b4_00ababa_evBoxOk 6 ⟨3535, 3599, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_142 :
    b4_00ababa_evBoxOk 6 ⟨3599, 3663, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_143 :
    b4_00ababa_evBoxOk 6 ⟨3663, 3727, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_144 :
    b4_00ababa_evBoxOk 6 ⟨3727, 3791, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_145 :
    b4_00ababa_evBoxOk 6 ⟨3791, 3855, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_146 :
    b4_00ababa_evBoxOk 6 ⟨3855, 3919, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_147 :
    b4_00ababa_evBoxOk 6 ⟨3919, 3983, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_148 :
    b4_00ababa_evBoxOk 6 ⟨3983, 4047, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_149 :
    b4_00ababa_evBoxOk 6 ⟨4047, 4111, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_150 :
    b4_00ababa_evBoxOk 6 ⟨4111, 4175, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_151 :
    b4_00ababa_evBoxOk 6 ⟨4175, 4239, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_152 :
    b4_00ababa_evBoxOk 6 ⟨4239, 4367, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_153 :
    b4_00ababa_evBoxOk 6 ⟨4367, 4495, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_154 :
    b4_00ababa_evBoxOk 6 ⟨4495, 4623, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_155 :
    b4_00ababa_evBoxOk 6 ⟨4623, 4751, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_156 :
    b4_00ababa_evBoxOk 6 ⟨4751, 4879, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_157 :
    b4_00ababa_evBoxOk 6 ⟨4879, 5007, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_158 :
    b4_00ababa_evBoxOk 6 ⟨5007, 5135, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_159 :
    b4_00ababa_evBoxOk 6 ⟨5135, 5263, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_160 :
    b4_00ababa_evBoxOk 6 ⟨5263, 5391, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_161 :
    b4_00ababa_evBoxOk 6 ⟨5391, 5519, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_162 :
    b4_00ababa_evBoxOk 6 ⟨5519, 5647, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_163 :
    b4_00ababa_evBoxOk 6 ⟨5647, 5775, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_164 :
    b4_00ababa_evBoxOk 6 ⟨5775, 5903, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_165 :
    b4_00ababa_evBoxOk 6 ⟨5903, 6031, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_166 :
    b4_00ababa_evBoxOk 6 ⟨6031, 6287, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_167 :
    b4_00ababa_evBoxOk 6 ⟨6287, 6543, 256, 12, 5, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_168 :
    b4_00ababa_evBoxOk 6 ⟨6543, 6799, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_169 :
    b4_00ababa_evBoxOk 6 ⟨6799, 7055, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_170 :
    b4_00ababa_evBoxOk 6 ⟨7055, 7311, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_171 :
    b4_00ababa_evBoxOk 6 ⟨7311, 7567, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_172 :
    b4_00ababa_evBoxOk 6 ⟨7567, 7823, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_173 :
    b4_00ababa_evBoxOk 6 ⟨7823, 8079, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_174 :
    b4_00ababa_evBoxOk 6 ⟨8079, 8335, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_175 :
    b4_00ababa_evBoxOk 6 ⟨8335, 8591, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_176 :
    b4_00ababa_evBoxOk 6 ⟨8591, 8847, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_177 :
    b4_00ababa_evBoxOk 6 ⟨8847, 9103, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_178 :
    b4_00ababa_evBoxOk 6 ⟨9103, 9359, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_179 :
    b4_00ababa_evBoxOk 6 ⟨9359, 9615, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_180 :
    b4_00ababa_evBoxOk 6 ⟨9615, 9871, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_181 :
    b4_00ababa_evBoxOk 6 ⟨9871, 10127, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_182 :
    b4_00ababa_evBoxOk 6 ⟨10127, 10639, 256, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_183 :
    b4_00ababa_evBoxOk 6 ⟨10639, 11151, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_184 :
    b4_00ababa_evBoxOk 6 ⟨11151, 11663, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_185 :
    b4_00ababa_evBoxOk 6 ⟨23326, 23951, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_186 :
    b4_00ababa_evBoxOk 6 ⟨23951, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      6 48 1
      2383 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      6 48 1
      7 1 (b4_00ababa_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_59 <|
  hr
private theorem b4_00ababa_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      6 48 1
      2911 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      6 48 1
      2383 256 (b4_00ababa_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_119 <|
  hr
private theorem b4_00ababa_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      6 48 1
      9615 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      6 48 1
      2911 256 (b4_00ababa_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_179 <|
  hr
private theorem b4_00ababa_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      6 48 1
      9615 256 b4_00ababa_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev6_186 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_00ababa_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      6 48 1
      7 1 b4_00ababa_ev6_boxes = true :=
  b4_00ababa_ev6_ok_s0 <|
  b4_00ababa_ev6_ok_s1 <|
  b4_00ababa_ev6_ok_s2 <|
  b4_00ababa_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
