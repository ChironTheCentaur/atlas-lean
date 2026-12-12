/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U02Core

/-!
# Mixed Even Chunk 4 for `[0.516,0.517]x[1.385,1.3855]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m9t01u_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01u_02_ev8_0 :
    m9t01u_02_evBoxOk 8 ⟨2304, 2305, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_1 :
    m9t01u_02_evBoxOk 8 ⟨2305, 2307, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_2 :
    m9t01u_02_evBoxOk 8 ⟨2307, 2311, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_3 :
    m9t01u_02_evBoxOk 8 ⟨2311, 2315, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_4 :
    m9t01u_02_evBoxOk 8 ⟨2315, 2319, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_5 :
    m9t01u_02_evBoxOk 8 ⟨2319, 2323, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_6 :
    m9t01u_02_evBoxOk 8 ⟨2323, 2327, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_7 :
    m9t01u_02_evBoxOk 8 ⟨2327, 2331, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_8 :
    m9t01u_02_evBoxOk 8 ⟨2331, 2335, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_9 :
    m9t01u_02_evBoxOk 8 ⟨2335, 2339, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_10 :
    m9t01u_02_evBoxOk 8 ⟨2339, 2343, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_11 :
    m9t01u_02_evBoxOk 8 ⟨2343, 2347, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_12 :
    m9t01u_02_evBoxOk 8 ⟨2347, 2351, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_13 :
    m9t01u_02_evBoxOk 8 ⟨2351, 2355, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_14 :
    m9t01u_02_evBoxOk 8 ⟨2355, 2359, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_15 :
    m9t01u_02_evBoxOk 8 ⟨2359, 2363, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_16 :
    m9t01u_02_evBoxOk 8 ⟨2363, 2367, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_17 :
    m9t01u_02_evBoxOk 8 ⟨2367, 2371, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_18 :
    m9t01u_02_evBoxOk 8 ⟨2371, 2375, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_19 :
    m9t01u_02_evBoxOk 8 ⟨2375, 2383, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_20 :
    m9t01u_02_evBoxOk 8 ⟨2383, 2391, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_21 :
    m9t01u_02_evBoxOk 8 ⟨2391, 2399, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_22 :
    m9t01u_02_evBoxOk 8 ⟨2399, 2407, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_23 :
    m9t01u_02_evBoxOk 8 ⟨2407, 2415, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_24 :
    m9t01u_02_evBoxOk 8 ⟨2415, 2423, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_25 :
    m9t01u_02_evBoxOk 8 ⟨2423, 2431, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_26 :
    m9t01u_02_evBoxOk 8 ⟨2431, 2439, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_27 :
    m9t01u_02_evBoxOk 8 ⟨2439, 2447, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_28 :
    m9t01u_02_evBoxOk 8 ⟨2447, 2455, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_29 :
    m9t01u_02_evBoxOk 8 ⟨2455, 2463, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_30 :
    m9t01u_02_evBoxOk 8 ⟨2463, 2471, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_31 :
    m9t01u_02_evBoxOk 8 ⟨2471, 2479, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_32 :
    m9t01u_02_evBoxOk 8 ⟨2479, 2487, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_33 :
    m9t01u_02_evBoxOk 8 ⟨2487, 2495, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_34 :
    m9t01u_02_evBoxOk 8 ⟨2495, 2503, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_35 :
    m9t01u_02_evBoxOk 8 ⟨2503, 2511, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_36 :
    m9t01u_02_evBoxOk 8 ⟨2511, 2519, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_37 :
    m9t01u_02_evBoxOk 8 ⟨2519, 2527, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_38 :
    m9t01u_02_evBoxOk 8 ⟨2527, 2535, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_39 :
    m9t01u_02_evBoxOk 8 ⟨2535, 2543, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_40 :
    m9t01u_02_evBoxOk 8 ⟨2543, 2551, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_41 :
    m9t01u_02_evBoxOk 8 ⟨2551, 2559, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_42 :
    m9t01u_02_evBoxOk 8 ⟨2559, 2567, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_43 :
    m9t01u_02_evBoxOk 8 ⟨2567, 2575, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_44 :
    m9t01u_02_evBoxOk 8 ⟨2575, 2583, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_45 :
    m9t01u_02_evBoxOk 8 ⟨2583, 2591, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_46 :
    m9t01u_02_evBoxOk 8 ⟨2591, 2599, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_47 :
    m9t01u_02_evBoxOk 8 ⟨2599, 2607, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_48 :
    m9t01u_02_evBoxOk 8 ⟨2607, 2615, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_49 :
    m9t01u_02_evBoxOk 8 ⟨2615, 2623, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_50 :
    m9t01u_02_evBoxOk 8 ⟨2623, 2631, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_51 :
    m9t01u_02_evBoxOk 8 ⟨2631, 2639, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_52 :
    m9t01u_02_evBoxOk 8 ⟨2639, 2647, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_53 :
    m9t01u_02_evBoxOk 8 ⟨2647, 2655, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_54 :
    m9t01u_02_evBoxOk 8 ⟨2655, 2663, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_55 :
    m9t01u_02_evBoxOk 8 ⟨2663, 2671, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_56 :
    m9t01u_02_evBoxOk 8 ⟨2671, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_57 :
    m9t01u_02_evBoxOk 8 ⟨2675, 2679, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_58 :
    m9t01u_02_evBoxOk 8 ⟨2679, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_59 :
    m9t01u_02_evBoxOk 8 ⟨2683, 2687, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_60 :
    m9t01u_02_evBoxOk 8 ⟨2687, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_61 :
    m9t01u_02_evBoxOk 8 ⟨2691, 2695, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_62 :
    m9t01u_02_evBoxOk 8 ⟨2695, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_63 :
    m9t01u_02_evBoxOk 8 ⟨2699, 2703, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_64 :
    m9t01u_02_evBoxOk 8 ⟨2703, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_65 :
    m9t01u_02_evBoxOk 8 ⟨2707, 2711, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_66 :
    m9t01u_02_evBoxOk 8 ⟨2711, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_67 :
    m9t01u_02_evBoxOk 8 ⟨2715, 2719, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_68 :
    m9t01u_02_evBoxOk 8 ⟨2719, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_69 :
    m9t01u_02_evBoxOk 8 ⟨2723, 2727, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_70 :
    m9t01u_02_evBoxOk 8 ⟨2727, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_71 :
    m9t01u_02_evBoxOk 8 ⟨2731, 2735, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_72 :
    m9t01u_02_evBoxOk 8 ⟨2735, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_73 :
    m9t01u_02_evBoxOk 8 ⟨2739, 2743, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_74 :
    m9t01u_02_evBoxOk 8 ⟨2743, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_75 :
    m9t01u_02_evBoxOk 8 ⟨2747, 2751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_76 :
    m9t01u_02_evBoxOk 8 ⟨2751, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_77 :
    m9t01u_02_evBoxOk 8 ⟨2755, 2763, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_78 :
    m9t01u_02_evBoxOk 8 ⟨2763, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_79 :
    m9t01u_02_evBoxOk 8 ⟨2771, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_80 :
    m9t01u_02_evBoxOk 8 ⟨2779, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_81 :
    m9t01u_02_evBoxOk 8 ⟨2787, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_82 :
    m9t01u_02_evBoxOk 8 ⟨2795, 2803, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_83 :
    m9t01u_02_evBoxOk 8 ⟨2803, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_84 :
    m9t01u_02_evBoxOk 8 ⟨2811, 2819, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_85 :
    m9t01u_02_evBoxOk 8 ⟨2819, 2827, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_86 :
    m9t01u_02_evBoxOk 8 ⟨2827, 2835, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_87 :
    m9t01u_02_evBoxOk 8 ⟨2835, 2843, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_88 :
    m9t01u_02_evBoxOk 8 ⟨2843, 2851, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_89 :
    m9t01u_02_evBoxOk 8 ⟨2851, 2867, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_90 :
    m9t01u_02_evBoxOk 8 ⟨2867, 2883, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_91 :
    m9t01u_02_evBoxOk 8 ⟨2883, 2899, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_92 :
    m9t01u_02_evBoxOk 8 ⟨2899, 2915, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_93 :
    m9t01u_02_evBoxOk 8 ⟨2915, 2931, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_94 :
    m9t01u_02_evBoxOk 8 ⟨2931, 2947, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_95 :
    m9t01u_02_evBoxOk 8 ⟨2947, 2963, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_96 :
    m9t01u_02_evBoxOk 8 ⟨2963, 2979, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_97 :
    m9t01u_02_evBoxOk 8 ⟨2979, 2995, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_98 :
    m9t01u_02_evBoxOk 8 ⟨2995, 3011, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_99 :
    m9t01u_02_evBoxOk 8 ⟨3011, 3027, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_100 :
    m9t01u_02_evBoxOk 8 ⟨3027, 3043, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_101 :
    m9t01u_02_evBoxOk 8 ⟨3043, 3059, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_102 :
    m9t01u_02_evBoxOk 8 ⟨3059, 3075, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_103 :
    m9t01u_02_evBoxOk 8 ⟨3075, 3091, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_104 :
    m9t01u_02_evBoxOk 8 ⟨3091, 3107, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_105 :
    m9t01u_02_evBoxOk 8 ⟨3107, 3123, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_106 :
    m9t01u_02_evBoxOk 8 ⟨3123, 3139, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_107 :
    m9t01u_02_evBoxOk 8 ⟨3139, 3171, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_108 :
    m9t01u_02_evBoxOk 8 ⟨3171, 3203, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_109 :
    m9t01u_02_evBoxOk 8 ⟨3203, 3235, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_110 :
    m9t01u_02_evBoxOk 8 ⟨3235, 3267, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_111 :
    m9t01u_02_evBoxOk 8 ⟨3267, 3299, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_112 :
    m9t01u_02_evBoxOk 8 ⟨3299, 3331, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_113 :
    m9t01u_02_evBoxOk 8 ⟨3331, 3363, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_114 :
    m9t01u_02_evBoxOk 8 ⟨3363, 3395, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_115 :
    m9t01u_02_evBoxOk 8 ⟨3395, 3427, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_116 :
    m9t01u_02_evBoxOk 8 ⟨3427, 3459, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_117 :
    m9t01u_02_evBoxOk 8 ⟨3459, 3491, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_118 :
    m9t01u_02_evBoxOk 8 ⟨3491, 3523, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_119 :
    m9t01u_02_evBoxOk 8 ⟨3523, 3555, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_120 :
    m9t01u_02_evBoxOk 8 ⟨3555, 3587, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_121 :
    m9t01u_02_evBoxOk 8 ⟨3587, 3619, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_122 :
    m9t01u_02_evBoxOk 8 ⟨3619, 3651, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_123 :
    m9t01u_02_evBoxOk 8 ⟨3651, 3683, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_124 :
    m9t01u_02_evBoxOk 8 ⟨3683, 3715, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_125 :
    m9t01u_02_evBoxOk 8 ⟨3715, 3747, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_126 :
    m9t01u_02_evBoxOk 8 ⟨3747, 3779, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_127 :
    m9t01u_02_evBoxOk 8 ⟨3779, 3811, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_128 :
    m9t01u_02_evBoxOk 8 ⟨3811, 3843, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_129 :
    m9t01u_02_evBoxOk 8 ⟨3843, 3875, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_130 :
    m9t01u_02_evBoxOk 8 ⟨3875, 3907, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_131 :
    m9t01u_02_evBoxOk 8 ⟨3907, 3939, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_132 :
    m9t01u_02_evBoxOk 8 ⟨3939, 3971, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_133 :
    m9t01u_02_evBoxOk 8 ⟨3971, 4003, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_134 :
    m9t01u_02_evBoxOk 8 ⟨4003, 4035, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_135 :
    m9t01u_02_evBoxOk 8 ⟨4035, 4067, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_136 :
    m9t01u_02_evBoxOk 8 ⟨4067, 4131, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_137 :
    m9t01u_02_evBoxOk 8 ⟨4131, 4195, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_138 :
    m9t01u_02_evBoxOk 8 ⟨4195, 4259, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_139 :
    m9t01u_02_evBoxOk 8 ⟨4259, 4323, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_140 :
    m9t01u_02_evBoxOk 8 ⟨4323, 4387, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_141 :
    m9t01u_02_evBoxOk 8 ⟨4387, 4451, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_142 :
    m9t01u_02_evBoxOk 8 ⟨4451, 4515, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_143 :
    m9t01u_02_evBoxOk 8 ⟨4515, 4579, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_144 :
    m9t01u_02_evBoxOk 8 ⟨4579, 4643, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_145 :
    m9t01u_02_evBoxOk 8 ⟨4643, 4707, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_146 :
    m9t01u_02_evBoxOk 8 ⟨4707, 4771, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_147 :
    m9t01u_02_evBoxOk 8 ⟨4771, 4835, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_148 :
    m9t01u_02_evBoxOk 8 ⟨4835, 4899, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_149 :
    m9t01u_02_evBoxOk 8 ⟨4899, 4963, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_150 :
    m9t01u_02_evBoxOk 8 ⟨4963, 5027, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_151 :
    m9t01u_02_evBoxOk 8 ⟨5027, 5091, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_152 :
    m9t01u_02_evBoxOk 8 ⟨5091, 5155, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_153 :
    m9t01u_02_evBoxOk 8 ⟨5155, 5219, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_154 :
    m9t01u_02_evBoxOk 8 ⟨5219, 5283, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_155 :
    m9t01u_02_evBoxOk 8 ⟨5283, 5347, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_156 :
    m9t01u_02_evBoxOk 8 ⟨5347, 5411, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_157 :
    m9t01u_02_evBoxOk 8 ⟨5411, 5475, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_158 :
    m9t01u_02_evBoxOk 8 ⟨5475, 5539, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_159 :
    m9t01u_02_evBoxOk 8 ⟨5539, 5603, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_160 :
    m9t01u_02_evBoxOk 8 ⟨5603, 5667, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_161 :
    m9t01u_02_evBoxOk 8 ⟨5667, 5795, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_162 :
    m9t01u_02_evBoxOk 8 ⟨5795, 5923, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_163 :
    m9t01u_02_evBoxOk 8 ⟨5923, 6051, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_164 :
    m9t01u_02_evBoxOk 8 ⟨6051, 6179, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_165 :
    m9t01u_02_evBoxOk 8 ⟨6179, 6307, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_166 :
    m9t01u_02_evBoxOk 8 ⟨6307, 6435, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_167 :
    m9t01u_02_evBoxOk 8 ⟨6435, 6563, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_168 :
    m9t01u_02_evBoxOk 8 ⟨6563, 6691, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_169 :
    m9t01u_02_evBoxOk 8 ⟨6691, 6819, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_170 :
    m9t01u_02_evBoxOk 8 ⟨6819, 6947, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_171 :
    m9t01u_02_evBoxOk 8 ⟨6947, 7075, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_172 :
    m9t01u_02_evBoxOk 8 ⟨7075, 7203, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_173 :
    m9t01u_02_evBoxOk 8 ⟨7203, 7331, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_174 :
    m9t01u_02_evBoxOk 8 ⟨7331, 7459, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_175 :
    m9t01u_02_evBoxOk 8 ⟨7459, 7587, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_176 :
    m9t01u_02_evBoxOk 8 ⟨7587, 7715, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_177 :
    m9t01u_02_evBoxOk 8 ⟨7715, 7843, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_178 :
    m9t01u_02_evBoxOk 8 ⟨7843, 7971, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_179 :
    m9t01u_02_evBoxOk 8 ⟨7971, 8099, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_180 :
    m9t01u_02_evBoxOk 8 ⟨8099, 8355, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_181 :
    m9t01u_02_evBoxOk 8 ⟨8355, 8611, 256, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_182 :
    m9t01u_02_evBoxOk 8 ⟨8611, 8867, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_183 :
    m9t01u_02_evBoxOk 8 ⟨8867, 9123, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_184 :
    m9t01u_02_evBoxOk 8 ⟨9123, 9379, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_185 :
    m9t01u_02_evBoxOk 8 ⟨9379, 9635, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_186 :
    m9t01u_02_evBoxOk 8 ⟨9635, 9891, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_187 :
    m9t01u_02_evBoxOk 8 ⟨9891, 10147, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_188 :
    m9t01u_02_evBoxOk 8 ⟨10147, 10403, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_189 :
    m9t01u_02_evBoxOk 8 ⟨10403, 10659, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_190 :
    m9t01u_02_evBoxOk 8 ⟨10659, 10915, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_191 :
    m9t01u_02_evBoxOk 8 ⟨10915, 11171, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_192 :
    m9t01u_02_evBoxOk 8 ⟨11171, 11427, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_193 :
    m9t01u_02_evBoxOk 8 ⟨11427, 11683, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_194 :
    m9t01u_02_evBoxOk 8 ⟨11683, 11939, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_195 :
    m9t01u_02_evBoxOk 8 ⟨11939, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t01u_02_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_m11 m9t01u_02_m12 m9t01u_02_m22
      m9t01u_02_m11Col m9t01u_02_m12Col m9t01u_02_m22Col
      m9t01u_02_hsI m9t01u_02_hσI m9t01u_02_heI
      8 48 1
      2687 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_m11 m9t01u_02_m12 m9t01u_02_m22
      m9t01u_02_m11Col m9t01u_02_m12Col m9t01u_02_m22Col
      m9t01u_02_hsI m9t01u_02_hσI m9t01u_02_heI
      8 48 1
      9 1 (m9t01u_02_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_59 <|
  hr
private theorem m9t01u_02_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_m11 m9t01u_02_m12 m9t01u_02_m22
      m9t01u_02_m11Col m9t01u_02_m12Col m9t01u_02_m22Col
      m9t01u_02_hsI m9t01u_02_hσI m9t01u_02_heI
      8 48 1
      3555 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_m11 m9t01u_02_m12 m9t01u_02_m22
      m9t01u_02_m11Col m9t01u_02_m12Col m9t01u_02_m22Col
      m9t01u_02_hsI m9t01u_02_hσI m9t01u_02_heI
      8 48 1
      2687 256 (m9t01u_02_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_119 <|
  hr
private theorem m9t01u_02_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_m11 m9t01u_02_m12 m9t01u_02_m22
      m9t01u_02_m11Col m9t01u_02_m12Col m9t01u_02_m22Col
      m9t01u_02_hsI m9t01u_02_hσI m9t01u_02_heI
      8 48 1
      8099 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_m11 m9t01u_02_m12 m9t01u_02_m22
      m9t01u_02_m11Col m9t01u_02_m12Col m9t01u_02_m22Col
      m9t01u_02_hsI m9t01u_02_hσI m9t01u_02_heI
      8 48 1
      3555 256 (m9t01u_02_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_179 <|
  hr
private theorem m9t01u_02_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_m11 m9t01u_02_m12 m9t01u_02_m22
      m9t01u_02_m11Col m9t01u_02_m12Col m9t01u_02_m22Col
      m9t01u_02_hsI m9t01u_02_hσI m9t01u_02_heI
      8 48 1
      8099 256 m9t01u_02_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t01u_02_ev8_195 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t01u_02_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_02_m11 m9t01u_02_m12 m9t01u_02_m22
      m9t01u_02_m11Col m9t01u_02_m12Col m9t01u_02_m22Col
      m9t01u_02_hsI m9t01u_02_hσI m9t01u_02_heI
      8 48 1
      9 1 m9t01u_02_ev8_boxes = true :=
  m9t01u_02_ev8_ok_s0 <|
  m9t01u_02_ev8_ok_s1 <|
  m9t01u_02_ev8_ok_s2 <|
  m9t01u_02_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
