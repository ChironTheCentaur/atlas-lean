/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03bCore

/-!
# Mixed Even Chunk 4 for `[0.5165,0.517]x[1.3855,1.386]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9t01u_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01u_03b_ev8_0 :
    m9t01u_03b_evBoxOk 8 ⟨2304, 2305, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_1 :
    m9t01u_03b_evBoxOk 8 ⟨2305, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_2 :
    m9t01u_03b_evBoxOk 8 ⟨2307, 2311, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_3 :
    m9t01u_03b_evBoxOk 8 ⟨2311, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_4 :
    m9t01u_03b_evBoxOk 8 ⟨2315, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_5 :
    m9t01u_03b_evBoxOk 8 ⟨2319, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_6 :
    m9t01u_03b_evBoxOk 8 ⟨2323, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_7 :
    m9t01u_03b_evBoxOk 8 ⟨2327, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_8 :
    m9t01u_03b_evBoxOk 8 ⟨2331, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_9 :
    m9t01u_03b_evBoxOk 8 ⟨2335, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_10 :
    m9t01u_03b_evBoxOk 8 ⟨2339, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_11 :
    m9t01u_03b_evBoxOk 8 ⟨2343, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_12 :
    m9t01u_03b_evBoxOk 8 ⟨2347, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_13 :
    m9t01u_03b_evBoxOk 8 ⟨2351, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_14 :
    m9t01u_03b_evBoxOk 8 ⟨2355, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_15 :
    m9t01u_03b_evBoxOk 8 ⟨2359, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_16 :
    m9t01u_03b_evBoxOk 8 ⟨2363, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_17 :
    m9t01u_03b_evBoxOk 8 ⟨2367, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_18 :
    m9t01u_03b_evBoxOk 8 ⟨2371, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_19 :
    m9t01u_03b_evBoxOk 8 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_20 :
    m9t01u_03b_evBoxOk 8 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_21 :
    m9t01u_03b_evBoxOk 8 ⟨2391, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_22 :
    m9t01u_03b_evBoxOk 8 ⟨2399, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_23 :
    m9t01u_03b_evBoxOk 8 ⟨2407, 2415, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_24 :
    m9t01u_03b_evBoxOk 8 ⟨2415, 2423, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_25 :
    m9t01u_03b_evBoxOk 8 ⟨2423, 2431, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_26 :
    m9t01u_03b_evBoxOk 8 ⟨2431, 2439, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_27 :
    m9t01u_03b_evBoxOk 8 ⟨2439, 2447, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_28 :
    m9t01u_03b_evBoxOk 8 ⟨2447, 2455, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_29 :
    m9t01u_03b_evBoxOk 8 ⟨2455, 2463, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_30 :
    m9t01u_03b_evBoxOk 8 ⟨2463, 2471, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_31 :
    m9t01u_03b_evBoxOk 8 ⟨2471, 2479, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_32 :
    m9t01u_03b_evBoxOk 8 ⟨2479, 2487, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_33 :
    m9t01u_03b_evBoxOk 8 ⟨2487, 2495, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_34 :
    m9t01u_03b_evBoxOk 8 ⟨2495, 2503, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_35 :
    m9t01u_03b_evBoxOk 8 ⟨2503, 2511, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_36 :
    m9t01u_03b_evBoxOk 8 ⟨2511, 2519, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_37 :
    m9t01u_03b_evBoxOk 8 ⟨2519, 2527, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_38 :
    m9t01u_03b_evBoxOk 8 ⟨2527, 2535, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_39 :
    m9t01u_03b_evBoxOk 8 ⟨2535, 2543, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_40 :
    m9t01u_03b_evBoxOk 8 ⟨2543, 2551, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_41 :
    m9t01u_03b_evBoxOk 8 ⟨2551, 2559, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_42 :
    m9t01u_03b_evBoxOk 8 ⟨2559, 2567, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_43 :
    m9t01u_03b_evBoxOk 8 ⟨2567, 2575, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_44 :
    m9t01u_03b_evBoxOk 8 ⟨2575, 2583, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_45 :
    m9t01u_03b_evBoxOk 8 ⟨2583, 2591, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_46 :
    m9t01u_03b_evBoxOk 8 ⟨2591, 2599, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_47 :
    m9t01u_03b_evBoxOk 8 ⟨2599, 2607, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_48 :
    m9t01u_03b_evBoxOk 8 ⟨2607, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_49 :
    m9t01u_03b_evBoxOk 8 ⟨2615, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_50 :
    m9t01u_03b_evBoxOk 8 ⟨2623, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_51 :
    m9t01u_03b_evBoxOk 8 ⟨2631, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_52 :
    m9t01u_03b_evBoxOk 8 ⟨2639, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_53 :
    m9t01u_03b_evBoxOk 8 ⟨2647, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_54 :
    m9t01u_03b_evBoxOk 8 ⟨2655, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_55 :
    m9t01u_03b_evBoxOk 8 ⟨2663, 2671, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_56 :
    m9t01u_03b_evBoxOk 8 ⟨2671, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_57 :
    m9t01u_03b_evBoxOk 8 ⟨2675, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_58 :
    m9t01u_03b_evBoxOk 8 ⟨2679, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_59 :
    m9t01u_03b_evBoxOk 8 ⟨2683, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_60 :
    m9t01u_03b_evBoxOk 8 ⟨2687, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_61 :
    m9t01u_03b_evBoxOk 8 ⟨2691, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_62 :
    m9t01u_03b_evBoxOk 8 ⟨2695, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_63 :
    m9t01u_03b_evBoxOk 8 ⟨2699, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_64 :
    m9t01u_03b_evBoxOk 8 ⟨2703, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_65 :
    m9t01u_03b_evBoxOk 8 ⟨2707, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_66 :
    m9t01u_03b_evBoxOk 8 ⟨2711, 2715, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_67 :
    m9t01u_03b_evBoxOk 8 ⟨2715, 2719, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_68 :
    m9t01u_03b_evBoxOk 8 ⟨2719, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_69 :
    m9t01u_03b_evBoxOk 8 ⟨2723, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_70 :
    m9t01u_03b_evBoxOk 8 ⟨2727, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_71 :
    m9t01u_03b_evBoxOk 8 ⟨2731, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_72 :
    m9t01u_03b_evBoxOk 8 ⟨2735, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_73 :
    m9t01u_03b_evBoxOk 8 ⟨2739, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_74 :
    m9t01u_03b_evBoxOk 8 ⟨2743, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_75 :
    m9t01u_03b_evBoxOk 8 ⟨2747, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_76 :
    m9t01u_03b_evBoxOk 8 ⟨2751, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_77 :
    m9t01u_03b_evBoxOk 8 ⟨2755, 2759, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_78 :
    m9t01u_03b_evBoxOk 8 ⟨2759, 2767, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_79 :
    m9t01u_03b_evBoxOk 8 ⟨2767, 2775, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_80 :
    m9t01u_03b_evBoxOk 8 ⟨2775, 2783, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_81 :
    m9t01u_03b_evBoxOk 8 ⟨2783, 2791, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_82 :
    m9t01u_03b_evBoxOk 8 ⟨2791, 2799, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_83 :
    m9t01u_03b_evBoxOk 8 ⟨2799, 2807, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_84 :
    m9t01u_03b_evBoxOk 8 ⟨2807, 2815, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_85 :
    m9t01u_03b_evBoxOk 8 ⟨2815, 2823, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_86 :
    m9t01u_03b_evBoxOk 8 ⟨2823, 2831, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_87 :
    m9t01u_03b_evBoxOk 8 ⟨2831, 2839, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_88 :
    m9t01u_03b_evBoxOk 8 ⟨2839, 2847, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_89 :
    m9t01u_03b_evBoxOk 8 ⟨2847, 2855, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_90 :
    m9t01u_03b_evBoxOk 8 ⟨2855, 2871, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_91 :
    m9t01u_03b_evBoxOk 8 ⟨2871, 2887, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_92 :
    m9t01u_03b_evBoxOk 8 ⟨2887, 2903, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_93 :
    m9t01u_03b_evBoxOk 8 ⟨2903, 2919, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_94 :
    m9t01u_03b_evBoxOk 8 ⟨2919, 2935, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_95 :
    m9t01u_03b_evBoxOk 8 ⟨2935, 2951, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_96 :
    m9t01u_03b_evBoxOk 8 ⟨2951, 2967, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_97 :
    m9t01u_03b_evBoxOk 8 ⟨2967, 2983, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_98 :
    m9t01u_03b_evBoxOk 8 ⟨2983, 2999, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_99 :
    m9t01u_03b_evBoxOk 8 ⟨2999, 3015, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_100 :
    m9t01u_03b_evBoxOk 8 ⟨3015, 3031, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_101 :
    m9t01u_03b_evBoxOk 8 ⟨3031, 3047, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_102 :
    m9t01u_03b_evBoxOk 8 ⟨3047, 3063, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_103 :
    m9t01u_03b_evBoxOk 8 ⟨3063, 3079, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_104 :
    m9t01u_03b_evBoxOk 8 ⟨3079, 3095, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_105 :
    m9t01u_03b_evBoxOk 8 ⟨3095, 3111, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_106 :
    m9t01u_03b_evBoxOk 8 ⟨3111, 3127, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_107 :
    m9t01u_03b_evBoxOk 8 ⟨3127, 3143, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_108 :
    m9t01u_03b_evBoxOk 8 ⟨3143, 3175, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_109 :
    m9t01u_03b_evBoxOk 8 ⟨3175, 3207, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_110 :
    m9t01u_03b_evBoxOk 8 ⟨3207, 3239, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_111 :
    m9t01u_03b_evBoxOk 8 ⟨3239, 3271, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_112 :
    m9t01u_03b_evBoxOk 8 ⟨3271, 3303, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_113 :
    m9t01u_03b_evBoxOk 8 ⟨3303, 3335, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_114 :
    m9t01u_03b_evBoxOk 8 ⟨3335, 3367, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_115 :
    m9t01u_03b_evBoxOk 8 ⟨3367, 3399, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_116 :
    m9t01u_03b_evBoxOk 8 ⟨3399, 3431, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_117 :
    m9t01u_03b_evBoxOk 8 ⟨3431, 3463, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_118 :
    m9t01u_03b_evBoxOk 8 ⟨3463, 3495, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_119 :
    m9t01u_03b_evBoxOk 8 ⟨3495, 3527, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_120 :
    m9t01u_03b_evBoxOk 8 ⟨3527, 3559, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_121 :
    m9t01u_03b_evBoxOk 8 ⟨3559, 3591, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_122 :
    m9t01u_03b_evBoxOk 8 ⟨3591, 3623, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_123 :
    m9t01u_03b_evBoxOk 8 ⟨3623, 3655, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_124 :
    m9t01u_03b_evBoxOk 8 ⟨3655, 3687, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_125 :
    m9t01u_03b_evBoxOk 8 ⟨3687, 3719, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_126 :
    m9t01u_03b_evBoxOk 8 ⟨3719, 3751, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_127 :
    m9t01u_03b_evBoxOk 8 ⟨3751, 3783, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_128 :
    m9t01u_03b_evBoxOk 8 ⟨3783, 3815, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_129 :
    m9t01u_03b_evBoxOk 8 ⟨3815, 3847, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_130 :
    m9t01u_03b_evBoxOk 8 ⟨3847, 3879, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_131 :
    m9t01u_03b_evBoxOk 8 ⟨3879, 3911, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_132 :
    m9t01u_03b_evBoxOk 8 ⟨3911, 3943, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_133 :
    m9t01u_03b_evBoxOk 8 ⟨3943, 3975, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_134 :
    m9t01u_03b_evBoxOk 8 ⟨3975, 4007, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_135 :
    m9t01u_03b_evBoxOk 8 ⟨4007, 4039, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_136 :
    m9t01u_03b_evBoxOk 8 ⟨4039, 4071, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_137 :
    m9t01u_03b_evBoxOk 8 ⟨4071, 4135, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_138 :
    m9t01u_03b_evBoxOk 8 ⟨4135, 4199, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_139 :
    m9t01u_03b_evBoxOk 8 ⟨4199, 4263, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_140 :
    m9t01u_03b_evBoxOk 8 ⟨4263, 4327, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_141 :
    m9t01u_03b_evBoxOk 8 ⟨4327, 4391, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_142 :
    m9t01u_03b_evBoxOk 8 ⟨4391, 4455, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_143 :
    m9t01u_03b_evBoxOk 8 ⟨4455, 4519, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_144 :
    m9t01u_03b_evBoxOk 8 ⟨4519, 4583, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_145 :
    m9t01u_03b_evBoxOk 8 ⟨4583, 4647, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_146 :
    m9t01u_03b_evBoxOk 8 ⟨4647, 4711, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_147 :
    m9t01u_03b_evBoxOk 8 ⟨4711, 4775, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_148 :
    m9t01u_03b_evBoxOk 8 ⟨4775, 4839, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_149 :
    m9t01u_03b_evBoxOk 8 ⟨4839, 4903, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_150 :
    m9t01u_03b_evBoxOk 8 ⟨4903, 4967, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_151 :
    m9t01u_03b_evBoxOk 8 ⟨4967, 5031, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_152 :
    m9t01u_03b_evBoxOk 8 ⟨5031, 5095, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_153 :
    m9t01u_03b_evBoxOk 8 ⟨5095, 5159, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_154 :
    m9t01u_03b_evBoxOk 8 ⟨5159, 5223, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_155 :
    m9t01u_03b_evBoxOk 8 ⟨5223, 5287, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_156 :
    m9t01u_03b_evBoxOk 8 ⟨5287, 5351, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_157 :
    m9t01u_03b_evBoxOk 8 ⟨5351, 5415, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_158 :
    m9t01u_03b_evBoxOk 8 ⟨5415, 5479, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_159 :
    m9t01u_03b_evBoxOk 8 ⟨5479, 5543, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_160 :
    m9t01u_03b_evBoxOk 8 ⟨5543, 5607, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_161 :
    m9t01u_03b_evBoxOk 8 ⟨5607, 5671, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_162 :
    m9t01u_03b_evBoxOk 8 ⟨5671, 5799, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_163 :
    m9t01u_03b_evBoxOk 8 ⟨5799, 5927, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_164 :
    m9t01u_03b_evBoxOk 8 ⟨5927, 6055, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_165 :
    m9t01u_03b_evBoxOk 8 ⟨6055, 6183, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_166 :
    m9t01u_03b_evBoxOk 8 ⟨6183, 6311, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_167 :
    m9t01u_03b_evBoxOk 8 ⟨6311, 6439, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_168 :
    m9t01u_03b_evBoxOk 8 ⟨6439, 6567, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_169 :
    m9t01u_03b_evBoxOk 8 ⟨6567, 6695, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_170 :
    m9t01u_03b_evBoxOk 8 ⟨6695, 6823, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_171 :
    m9t01u_03b_evBoxOk 8 ⟨6823, 6951, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_172 :
    m9t01u_03b_evBoxOk 8 ⟨6951, 7079, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_173 :
    m9t01u_03b_evBoxOk 8 ⟨7079, 7207, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_174 :
    m9t01u_03b_evBoxOk 8 ⟨7207, 7335, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_175 :
    m9t01u_03b_evBoxOk 8 ⟨7335, 7463, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_176 :
    m9t01u_03b_evBoxOk 8 ⟨7463, 7591, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_177 :
    m9t01u_03b_evBoxOk 8 ⟨7591, 7719, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_178 :
    m9t01u_03b_evBoxOk 8 ⟨7719, 7847, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_179 :
    m9t01u_03b_evBoxOk 8 ⟨7847, 7975, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_180 :
    m9t01u_03b_evBoxOk 8 ⟨7975, 8103, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_181 :
    m9t01u_03b_evBoxOk 8 ⟨8103, 8359, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_182 :
    m9t01u_03b_evBoxOk 8 ⟨8359, 8615, 256, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_183 :
    m9t01u_03b_evBoxOk 8 ⟨8615, 8871, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_184 :
    m9t01u_03b_evBoxOk 8 ⟨8871, 9127, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_185 :
    m9t01u_03b_evBoxOk 8 ⟨9127, 9383, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_186 :
    m9t01u_03b_evBoxOk 8 ⟨9383, 9639, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_187 :
    m9t01u_03b_evBoxOk 8 ⟨9639, 9895, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_188 :
    m9t01u_03b_evBoxOk 8 ⟨9895, 10151, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_189 :
    m9t01u_03b_evBoxOk 8 ⟨10151, 10407, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_190 :
    m9t01u_03b_evBoxOk 8 ⟨10407, 10663, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_191 :
    m9t01u_03b_evBoxOk 8 ⟨10663, 10919, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_192 :
    m9t01u_03b_evBoxOk 8 ⟨10919, 11175, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_193 :
    m9t01u_03b_evBoxOk 8 ⟨11175, 11431, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_194 :
    m9t01u_03b_evBoxOk 8 ⟨11431, 11687, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_195 :
    m9t01u_03b_evBoxOk 8 ⟨11687, 11943, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_196 :
    m9t01u_03b_evBoxOk 8 ⟨11943, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_03b_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      8 48 1
      2687 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      8 48 1
      9 1 (m9t01u_03b_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_59 <|
  hr
private theorem m9t01u_03b_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      8 48 1
      3527 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      8 48 1
      2687 256 (m9t01u_03b_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_119 <|
  hr
private theorem m9t01u_03b_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      8 48 1
      7975 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      8 48 1
      3527 256 (m9t01u_03b_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_179 <|
  hr
private theorem m9t01u_03b_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      8 48 1
      7975 256 m9t01u_03b_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_03b_ev8_196 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t01u_03b_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03b_m11 m9t01u_03b_m12 m9t01u_03b_m22
      m9t01u_03b_m11Col m9t01u_03b_m12Col m9t01u_03b_m22Col
      m9t01u_03b_hsI m9t01u_03b_hσI m9t01u_03b_heI
      8 48 1
      9 1 m9t01u_03b_ev8_boxes = true :=
  m9t01u_03b_ev8_ok_s0 <|
  m9t01u_03b_ev8_ok_s1 <|
  m9t01u_03b_ev8_ok_s2 <|
  m9t01u_03b_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
