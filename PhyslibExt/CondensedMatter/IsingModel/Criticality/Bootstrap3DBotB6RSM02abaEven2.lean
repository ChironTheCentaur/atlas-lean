/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abaCore

/-!
# Mixed Even Chunk 2 for `[0.5175,0.517531]x[1.3998,1.3999]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6rsm_02aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02aba_ev4_0 :
    b6rsm_02aba_evBoxOk 4 ⟨2560, 2561, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_1 :
    b6rsm_02aba_evBoxOk 4 ⟨2561, 2563, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_2 :
    b6rsm_02aba_evBoxOk 4 ⟨2563, 2567, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_3 :
    b6rsm_02aba_evBoxOk 4 ⟨2567, 2571, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_4 :
    b6rsm_02aba_evBoxOk 4 ⟨2571, 2579, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_5 :
    b6rsm_02aba_evBoxOk 4 ⟨2579, 2587, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_6 :
    b6rsm_02aba_evBoxOk 4 ⟨2587, 2595, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_7 :
    b6rsm_02aba_evBoxOk 4 ⟨2595, 2603, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_8 :
    b6rsm_02aba_evBoxOk 4 ⟨2603, 2611, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_9 :
    b6rsm_02aba_evBoxOk 4 ⟨2611, 2619, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_10 :
    b6rsm_02aba_evBoxOk 4 ⟨2619, 2627, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_11 :
    b6rsm_02aba_evBoxOk 4 ⟨2627, 2631, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_12 :
    b6rsm_02aba_evBoxOk 4 ⟨2631, 2635, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_13 :
    b6rsm_02aba_evBoxOk 4 ⟨2635, 2639, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_14 :
    b6rsm_02aba_evBoxOk 4 ⟨2639, 2643, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_15 :
    b6rsm_02aba_evBoxOk 4 ⟨2643, 2647, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_16 :
    b6rsm_02aba_evBoxOk 4 ⟨2647, 2651, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_17 :
    b6rsm_02aba_evBoxOk 4 ⟨2651, 2655, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_18 :
    b6rsm_02aba_evBoxOk 4 ⟨2655, 2659, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_19 :
    b6rsm_02aba_evBoxOk 4 ⟨2659, 2663, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_20 :
    b6rsm_02aba_evBoxOk 4 ⟨2663, 2667, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_21 :
    b6rsm_02aba_evBoxOk 4 ⟨2667, 2671, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_22 :
    b6rsm_02aba_evBoxOk 4 ⟨2671, 2675, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_23 :
    b6rsm_02aba_evBoxOk 4 ⟨2675, 2683, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_24 :
    b6rsm_02aba_evBoxOk 4 ⟨2683, 2691, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_25 :
    b6rsm_02aba_evBoxOk 4 ⟨2691, 2699, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_26 :
    b6rsm_02aba_evBoxOk 4 ⟨2699, 2707, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_27 :
    b6rsm_02aba_evBoxOk 4 ⟨2707, 2715, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_28 :
    b6rsm_02aba_evBoxOk 4 ⟨2715, 2723, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_29 :
    b6rsm_02aba_evBoxOk 4 ⟨2723, 2731, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_30 :
    b6rsm_02aba_evBoxOk 4 ⟨2731, 2739, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_31 :
    b6rsm_02aba_evBoxOk 4 ⟨2739, 2747, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_32 :
    b6rsm_02aba_evBoxOk 4 ⟨2747, 2755, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_33 :
    b6rsm_02aba_evBoxOk 4 ⟨2755, 2763, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_34 :
    b6rsm_02aba_evBoxOk 4 ⟨2763, 2771, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_35 :
    b6rsm_02aba_evBoxOk 4 ⟨2771, 2779, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_36 :
    b6rsm_02aba_evBoxOk 4 ⟨2779, 2787, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_37 :
    b6rsm_02aba_evBoxOk 4 ⟨2787, 2795, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_38 :
    b6rsm_02aba_evBoxOk 4 ⟨2795, 2803, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_39 :
    b6rsm_02aba_evBoxOk 4 ⟨2803, 2811, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_40 :
    b6rsm_02aba_evBoxOk 4 ⟨2811, 2819, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_41 :
    b6rsm_02aba_evBoxOk 4 ⟨2819, 2827, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_42 :
    b6rsm_02aba_evBoxOk 4 ⟨2827, 2835, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_43 :
    b6rsm_02aba_evBoxOk 4 ⟨2835, 2843, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_44 :
    b6rsm_02aba_evBoxOk 4 ⟨2843, 2851, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_45 :
    b6rsm_02aba_evBoxOk 4 ⟨2851, 2855, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_46 :
    b6rsm_02aba_evBoxOk 4 ⟨2855, 2859, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_47 :
    b6rsm_02aba_evBoxOk 4 ⟨2859, 2863, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_48 :
    b6rsm_02aba_evBoxOk 4 ⟨2863, 2867, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_49 :
    b6rsm_02aba_evBoxOk 4 ⟨2867, 2871, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_50 :
    b6rsm_02aba_evBoxOk 4 ⟨2871, 2875, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_51 :
    b6rsm_02aba_evBoxOk 4 ⟨2875, 2879, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_52 :
    b6rsm_02aba_evBoxOk 4 ⟨2879, 2883, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_53 :
    b6rsm_02aba_evBoxOk 4 ⟨2883, 2887, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_54 :
    b6rsm_02aba_evBoxOk 4 ⟨2887, 2891, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_55 :
    b6rsm_02aba_evBoxOk 4 ⟨2891, 2895, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_56 :
    b6rsm_02aba_evBoxOk 4 ⟨2895, 2899, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_57 :
    b6rsm_02aba_evBoxOk 4 ⟨2899, 2903, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_58 :
    b6rsm_02aba_evBoxOk 4 ⟨2903, 2907, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_59 :
    b6rsm_02aba_evBoxOk 4 ⟨2907, 2911, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_60 :
    b6rsm_02aba_evBoxOk 4 ⟨2911, 2915, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_61 :
    b6rsm_02aba_evBoxOk 4 ⟨2915, 2919, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_62 :
    b6rsm_02aba_evBoxOk 4 ⟨2919, 2923, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_63 :
    b6rsm_02aba_evBoxOk 4 ⟨2923, 2927, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_64 :
    b6rsm_02aba_evBoxOk 4 ⟨2927, 2931, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_65 :
    b6rsm_02aba_evBoxOk 4 ⟨2931, 2935, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_66 :
    b6rsm_02aba_evBoxOk 4 ⟨2935, 2939, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_67 :
    b6rsm_02aba_evBoxOk 4 ⟨2939, 2943, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_68 :
    b6rsm_02aba_evBoxOk 4 ⟨2943, 2947, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_69 :
    b6rsm_02aba_evBoxOk 4 ⟨2947, 2951, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_70 :
    b6rsm_02aba_evBoxOk 4 ⟨2951, 2955, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_71 :
    b6rsm_02aba_evBoxOk 4 ⟨2955, 2959, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_72 :
    b6rsm_02aba_evBoxOk 4 ⟨2959, 2963, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_73 :
    b6rsm_02aba_evBoxOk 4 ⟨2963, 2967, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_74 :
    b6rsm_02aba_evBoxOk 4 ⟨2967, 2971, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_75 :
    b6rsm_02aba_evBoxOk 4 ⟨2971, 2975, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_76 :
    b6rsm_02aba_evBoxOk 4 ⟨2975, 2979, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_77 :
    b6rsm_02aba_evBoxOk 4 ⟨2979, 2983, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_78 :
    b6rsm_02aba_evBoxOk 4 ⟨2983, 2987, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_79 :
    b6rsm_02aba_evBoxOk 4 ⟨2987, 2995, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_80 :
    b6rsm_02aba_evBoxOk 4 ⟨2995, 3003, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_81 :
    b6rsm_02aba_evBoxOk 4 ⟨3003, 3011, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_82 :
    b6rsm_02aba_evBoxOk 4 ⟨3011, 3019, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_83 :
    b6rsm_02aba_evBoxOk 4 ⟨3019, 3027, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_84 :
    b6rsm_02aba_evBoxOk 4 ⟨3027, 3035, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_85 :
    b6rsm_02aba_evBoxOk 4 ⟨3035, 3043, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_86 :
    b6rsm_02aba_evBoxOk 4 ⟨3043, 3051, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_87 :
    b6rsm_02aba_evBoxOk 4 ⟨3051, 3059, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_88 :
    b6rsm_02aba_evBoxOk 4 ⟨3059, 3067, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_89 :
    b6rsm_02aba_evBoxOk 4 ⟨3067, 3075, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_90 :
    b6rsm_02aba_evBoxOk 4 ⟨3075, 3083, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_91 :
    b6rsm_02aba_evBoxOk 4 ⟨3083, 3091, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_92 :
    b6rsm_02aba_evBoxOk 4 ⟨3091, 3099, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_93 :
    b6rsm_02aba_evBoxOk 4 ⟨3099, 3107, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_94 :
    b6rsm_02aba_evBoxOk 4 ⟨3107, 3115, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_95 :
    b6rsm_02aba_evBoxOk 4 ⟨3115, 3123, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_96 :
    b6rsm_02aba_evBoxOk 4 ⟨3123, 3131, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_97 :
    b6rsm_02aba_evBoxOk 4 ⟨3131, 3139, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_98 :
    b6rsm_02aba_evBoxOk 4 ⟨3139, 3147, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_99 :
    b6rsm_02aba_evBoxOk 4 ⟨3147, 3155, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_100 :
    b6rsm_02aba_evBoxOk 4 ⟨3155, 3163, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_101 :
    b6rsm_02aba_evBoxOk 4 ⟨3163, 3171, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_102 :
    b6rsm_02aba_evBoxOk 4 ⟨3171, 3179, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_103 :
    b6rsm_02aba_evBoxOk 4 ⟨3179, 3187, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_104 :
    b6rsm_02aba_evBoxOk 4 ⟨3187, 3195, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_105 :
    b6rsm_02aba_evBoxOk 4 ⟨3195, 3203, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_106 :
    b6rsm_02aba_evBoxOk 4 ⟨3203, 3211, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_107 :
    b6rsm_02aba_evBoxOk 4 ⟨3211, 3219, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_108 :
    b6rsm_02aba_evBoxOk 4 ⟨3219, 3227, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_109 :
    b6rsm_02aba_evBoxOk 4 ⟨3227, 3235, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_110 :
    b6rsm_02aba_evBoxOk 4 ⟨3235, 3251, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_111 :
    b6rsm_02aba_evBoxOk 4 ⟨3251, 3267, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_112 :
    b6rsm_02aba_evBoxOk 4 ⟨3267, 3283, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_113 :
    b6rsm_02aba_evBoxOk 4 ⟨3283, 3299, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_114 :
    b6rsm_02aba_evBoxOk 4 ⟨3299, 3315, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_115 :
    b6rsm_02aba_evBoxOk 4 ⟨3315, 3331, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_116 :
    b6rsm_02aba_evBoxOk 4 ⟨3331, 3347, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_117 :
    b6rsm_02aba_evBoxOk 4 ⟨3347, 3363, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_118 :
    b6rsm_02aba_evBoxOk 4 ⟨3363, 3379, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_119 :
    b6rsm_02aba_evBoxOk 4 ⟨3379, 3395, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_120 :
    b6rsm_02aba_evBoxOk 4 ⟨3395, 3411, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_121 :
    b6rsm_02aba_evBoxOk 4 ⟨3411, 3427, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_122 :
    b6rsm_02aba_evBoxOk 4 ⟨3427, 3443, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_123 :
    b6rsm_02aba_evBoxOk 4 ⟨3443, 3459, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_124 :
    b6rsm_02aba_evBoxOk 4 ⟨3459, 3475, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_125 :
    b6rsm_02aba_evBoxOk 4 ⟨3475, 3491, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_126 :
    b6rsm_02aba_evBoxOk 4 ⟨3491, 3507, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_127 :
    b6rsm_02aba_evBoxOk 4 ⟨3507, 3523, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_128 :
    b6rsm_02aba_evBoxOk 4 ⟨3523, 3539, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_129 :
    b6rsm_02aba_evBoxOk 4 ⟨3539, 3547, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_130 :
    b6rsm_02aba_evBoxOk 4 ⟨3547, 3555, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_131 :
    b6rsm_02aba_evBoxOk 4 ⟨3555, 3563, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_132 :
    b6rsm_02aba_evBoxOk 4 ⟨3563, 3571, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_133 :
    b6rsm_02aba_evBoxOk 4 ⟨3571, 3579, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_134 :
    b6rsm_02aba_evBoxOk 4 ⟨3579, 3587, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_135 :
    b6rsm_02aba_evBoxOk 4 ⟨3587, 3595, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_136 :
    b6rsm_02aba_evBoxOk 4 ⟨3595, 3603, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_137 :
    b6rsm_02aba_evBoxOk 4 ⟨3603, 3611, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_138 :
    b6rsm_02aba_evBoxOk 4 ⟨3611, 3619, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_139 :
    b6rsm_02aba_evBoxOk 4 ⟨3619, 3627, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_140 :
    b6rsm_02aba_evBoxOk 4 ⟨3627, 3635, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_141 :
    b6rsm_02aba_evBoxOk 4 ⟨3635, 3643, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_142 :
    b6rsm_02aba_evBoxOk 4 ⟨3643, 3651, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_143 :
    b6rsm_02aba_evBoxOk 4 ⟨3651, 3659, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_144 :
    b6rsm_02aba_evBoxOk 4 ⟨3659, 3667, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_145 :
    b6rsm_02aba_evBoxOk 4 ⟨3667, 3675, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_146 :
    b6rsm_02aba_evBoxOk 4 ⟨3675, 3683, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_147 :
    b6rsm_02aba_evBoxOk 4 ⟨3683, 3691, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_148 :
    b6rsm_02aba_evBoxOk 4 ⟨3691, 3699, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_149 :
    b6rsm_02aba_evBoxOk 4 ⟨3699, 3707, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_150 :
    b6rsm_02aba_evBoxOk 4 ⟨3707, 3715, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_151 :
    b6rsm_02aba_evBoxOk 4 ⟨3715, 3723, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_152 :
    b6rsm_02aba_evBoxOk 4 ⟨3723, 3731, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_153 :
    b6rsm_02aba_evBoxOk 4 ⟨3731, 3739, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_154 :
    b6rsm_02aba_evBoxOk 4 ⟨3739, 3747, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_155 :
    b6rsm_02aba_evBoxOk 4 ⟨3747, 3755, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_156 :
    b6rsm_02aba_evBoxOk 4 ⟨3755, 3763, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_157 :
    b6rsm_02aba_evBoxOk 4 ⟨3763, 3771, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_158 :
    b6rsm_02aba_evBoxOk 4 ⟨3771, 3779, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_159 :
    b6rsm_02aba_evBoxOk 4 ⟨3779, 3787, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_160 :
    b6rsm_02aba_evBoxOk 4 ⟨3787, 3795, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_161 :
    b6rsm_02aba_evBoxOk 4 ⟨3795, 3803, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_162 :
    b6rsm_02aba_evBoxOk 4 ⟨3803, 3811, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_163 :
    b6rsm_02aba_evBoxOk 4 ⟨3811, 3815, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_164 :
    b6rsm_02aba_evBoxOk 4 ⟨3815, 3819, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_165 :
    b6rsm_02aba_evBoxOk 4 ⟨3819, 3823, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_166 :
    b6rsm_02aba_evBoxOk 4 ⟨3823, 3827, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_167 :
    b6rsm_02aba_evBoxOk 4 ⟨3827, 3831, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_168 :
    b6rsm_02aba_evBoxOk 4 ⟨3831, 3835, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_169 :
    b6rsm_02aba_evBoxOk 4 ⟨3835, 3839, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_170 :
    b6rsm_02aba_evBoxOk 4 ⟨3839, 3843, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_171 :
    b6rsm_02aba_evBoxOk 4 ⟨3843, 3847, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_172 :
    b6rsm_02aba_evBoxOk 4 ⟨3847, 3851, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_173 :
    b6rsm_02aba_evBoxOk 4 ⟨3851, 3855, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_174 :
    b6rsm_02aba_evBoxOk 4 ⟨3855, 3859, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_175 :
    b6rsm_02aba_evBoxOk 4 ⟨3859, 3863, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_176 :
    b6rsm_02aba_evBoxOk 4 ⟨3863, 3867, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_177 :
    b6rsm_02aba_evBoxOk 4 ⟨3867, 3871, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_178 :
    b6rsm_02aba_evBoxOk 4 ⟨3871, 3875, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_179 :
    b6rsm_02aba_evBoxOk 4 ⟨3875, 3879, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_180 :
    b6rsm_02aba_evBoxOk 4 ⟨3879, 3883, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_181 :
    b6rsm_02aba_evBoxOk 4 ⟨3883, 3887, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_182 :
    b6rsm_02aba_evBoxOk 4 ⟨3887, 3891, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_183 :
    b6rsm_02aba_evBoxOk 4 ⟨3891, 3895, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_184 :
    b6rsm_02aba_evBoxOk 4 ⟨3895, 3899, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_185 :
    b6rsm_02aba_evBoxOk 4 ⟨3899, 3903, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_186 :
    b6rsm_02aba_evBoxOk 4 ⟨3903, 3907, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_187 :
    b6rsm_02aba_evBoxOk 4 ⟨3907, 3911, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_188 :
    b6rsm_02aba_evBoxOk 4 ⟨3911, 3915, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_189 :
    b6rsm_02aba_evBoxOk 4 ⟨3915, 3919, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_190 :
    b6rsm_02aba_evBoxOk 4 ⟨3919, 3923, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_191 :
    b6rsm_02aba_evBoxOk 4 ⟨3923, 3927, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_192 :
    b6rsm_02aba_evBoxOk 4 ⟨3927, 3931, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_193 :
    b6rsm_02aba_evBoxOk 4 ⟨3931, 3935, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_194 :
    b6rsm_02aba_evBoxOk 4 ⟨3935, 3939, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_195 :
    b6rsm_02aba_evBoxOk 4 ⟨3939, 3943, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_196 :
    b6rsm_02aba_evBoxOk 4 ⟨3943, 3947, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_197 :
    b6rsm_02aba_evBoxOk 4 ⟨3947, 3951, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_198 :
    b6rsm_02aba_evBoxOk 4 ⟨3951, 3955, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_199 :
    b6rsm_02aba_evBoxOk 4 ⟨3955, 3959, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_200 :
    b6rsm_02aba_evBoxOk 4 ⟨3959, 3963, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_201 :
    b6rsm_02aba_evBoxOk 4 ⟨3963, 3967, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_202 :
    b6rsm_02aba_evBoxOk 4 ⟨3967, 3971, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_203 :
    b6rsm_02aba_evBoxOk 4 ⟨3971, 3975, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_204 :
    b6rsm_02aba_evBoxOk 4 ⟨3975, 3979, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_205 :
    b6rsm_02aba_evBoxOk 4 ⟨3979, 3983, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_206 :
    b6rsm_02aba_evBoxOk 4 ⟨3983, 3987, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_207 :
    b6rsm_02aba_evBoxOk 4 ⟨3987, 3991, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_208 :
    b6rsm_02aba_evBoxOk 4 ⟨3991, 3995, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_209 :
    b6rsm_02aba_evBoxOk 4 ⟨3995, 3999, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_210 :
    b6rsm_02aba_evBoxOk 4 ⟨3999, 4003, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_211 :
    b6rsm_02aba_evBoxOk 4 ⟨4003, 4007, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_212 :
    b6rsm_02aba_evBoxOk 4 ⟨4007, 4011, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_213 :
    b6rsm_02aba_evBoxOk 4 ⟨4011, 4015, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_214 :
    b6rsm_02aba_evBoxOk 4 ⟨4015, 4019, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_215 :
    b6rsm_02aba_evBoxOk 4 ⟨4019, 4023, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_216 :
    b6rsm_02aba_evBoxOk 4 ⟨4023, 4027, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_217 :
    b6rsm_02aba_evBoxOk 4 ⟨4027, 4031, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_218 :
    b6rsm_02aba_evBoxOk 4 ⟨4031, 4035, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_219 :
    b6rsm_02aba_evBoxOk 4 ⟨4035, 4039, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_220 :
    b6rsm_02aba_evBoxOk 4 ⟨4039, 4043, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_221 :
    b6rsm_02aba_evBoxOk 4 ⟨4043, 4047, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_222 :
    b6rsm_02aba_evBoxOk 4 ⟨4047, 4051, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_223 :
    b6rsm_02aba_evBoxOk 4 ⟨4051, 4055, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_224 :
    b6rsm_02aba_evBoxOk 4 ⟨4055, 4059, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_225 :
    b6rsm_02aba_evBoxOk 4 ⟨4059, 4063, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_226 :
    b6rsm_02aba_evBoxOk 4 ⟨4063, 4067, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_227 :
    b6rsm_02aba_evBoxOk 4 ⟨4067, 4075, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_228 :
    b6rsm_02aba_evBoxOk 4 ⟨4075, 4083, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_229 :
    b6rsm_02aba_evBoxOk 4 ⟨4083, 4091, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_230 :
    b6rsm_02aba_evBoxOk 4 ⟨4091, 4099, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_231 :
    b6rsm_02aba_evBoxOk 4 ⟨4099, 4107, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_232 :
    b6rsm_02aba_evBoxOk 4 ⟨4107, 4115, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_233 :
    b6rsm_02aba_evBoxOk 4 ⟨4115, 4123, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_234 :
    b6rsm_02aba_evBoxOk 4 ⟨4123, 4131, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_235 :
    b6rsm_02aba_evBoxOk 4 ⟨4131, 4139, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_236 :
    b6rsm_02aba_evBoxOk 4 ⟨4139, 4147, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_237 :
    b6rsm_02aba_evBoxOk 4 ⟨4147, 4155, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_238 :
    b6rsm_02aba_evBoxOk 4 ⟨4155, 4163, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_239 :
    b6rsm_02aba_evBoxOk 4 ⟨4163, 4171, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_240 :
    b6rsm_02aba_evBoxOk 4 ⟨4171, 4179, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_241 :
    b6rsm_02aba_evBoxOk 4 ⟨4179, 4187, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_242 :
    b6rsm_02aba_evBoxOk 4 ⟨4187, 4195, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_243 :
    b6rsm_02aba_evBoxOk 4 ⟨4195, 4203, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_244 :
    b6rsm_02aba_evBoxOk 4 ⟨4203, 4211, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_245 :
    b6rsm_02aba_evBoxOk 4 ⟨4211, 4219, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_246 :
    b6rsm_02aba_evBoxOk 4 ⟨4219, 4227, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_247 :
    b6rsm_02aba_evBoxOk 4 ⟨4227, 4235, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_248 :
    b6rsm_02aba_evBoxOk 4 ⟨4235, 4243, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_249 :
    b6rsm_02aba_evBoxOk 4 ⟨4243, 4251, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_250 :
    b6rsm_02aba_evBoxOk 4 ⟨4251, 4259, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_251 :
    b6rsm_02aba_evBoxOk 4 ⟨4259, 4267, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_252 :
    b6rsm_02aba_evBoxOk 4 ⟨4267, 4275, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_253 :
    b6rsm_02aba_evBoxOk 4 ⟨4275, 4283, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_254 :
    b6rsm_02aba_evBoxOk 4 ⟨4283, 4291, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_255 :
    b6rsm_02aba_evBoxOk 4 ⟨4291, 4299, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_256 :
    b6rsm_02aba_evBoxOk 4 ⟨4299, 4307, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_257 :
    b6rsm_02aba_evBoxOk 4 ⟨4307, 4315, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_258 :
    b6rsm_02aba_evBoxOk 4 ⟨4315, 4323, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_259 :
    b6rsm_02aba_evBoxOk 4 ⟨4323, 4331, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_260 :
    b6rsm_02aba_evBoxOk 4 ⟨4331, 4339, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_261 :
    b6rsm_02aba_evBoxOk 4 ⟨4339, 4347, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_262 :
    b6rsm_02aba_evBoxOk 4 ⟨4347, 4355, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_263 :
    b6rsm_02aba_evBoxOk 4 ⟨4355, 4363, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_264 :
    b6rsm_02aba_evBoxOk 4 ⟨4363, 4371, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_265 :
    b6rsm_02aba_evBoxOk 4 ⟨4371, 4379, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_266 :
    b6rsm_02aba_evBoxOk 4 ⟨4379, 4387, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_267 :
    b6rsm_02aba_evBoxOk 4 ⟨4387, 4395, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_268 :
    b6rsm_02aba_evBoxOk 4 ⟨4395, 4403, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_269 :
    b6rsm_02aba_evBoxOk 4 ⟨4403, 4411, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_270 :
    b6rsm_02aba_evBoxOk 4 ⟨4411, 4419, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_271 :
    b6rsm_02aba_evBoxOk 4 ⟨4419, 4427, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_272 :
    b6rsm_02aba_evBoxOk 4 ⟨4427, 4435, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_273 :
    b6rsm_02aba_evBoxOk 4 ⟨4435, 4443, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_274 :
    b6rsm_02aba_evBoxOk 4 ⟨4443, 4451, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_275 :
    b6rsm_02aba_evBoxOk 4 ⟨4451, 4459, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_276 :
    b6rsm_02aba_evBoxOk 4 ⟨4459, 4467, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_277 :
    b6rsm_02aba_evBoxOk 4 ⟨4467, 4475, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_278 :
    b6rsm_02aba_evBoxOk 4 ⟨4475, 4483, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_279 :
    b6rsm_02aba_evBoxOk 4 ⟨4483, 4491, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_280 :
    b6rsm_02aba_evBoxOk 4 ⟨4491, 4499, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_281 :
    b6rsm_02aba_evBoxOk 4 ⟨4499, 4507, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_282 :
    b6rsm_02aba_evBoxOk 4 ⟨4507, 4515, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_283 :
    b6rsm_02aba_evBoxOk 4 ⟨4515, 4523, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_284 :
    b6rsm_02aba_evBoxOk 4 ⟨4523, 4531, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_285 :
    b6rsm_02aba_evBoxOk 4 ⟨4531, 4539, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_286 :
    b6rsm_02aba_evBoxOk 4 ⟨4539, 4547, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_287 :
    b6rsm_02aba_evBoxOk 4 ⟨4547, 4555, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_288 :
    b6rsm_02aba_evBoxOk 4 ⟨4555, 4563, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_289 :
    b6rsm_02aba_evBoxOk 4 ⟨4563, 4579, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_290 :
    b6rsm_02aba_evBoxOk 4 ⟨4579, 4595, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_291 :
    b6rsm_02aba_evBoxOk 4 ⟨4595, 4611, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_292 :
    b6rsm_02aba_evBoxOk 4 ⟨4611, 4627, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_293 :
    b6rsm_02aba_evBoxOk 4 ⟨4627, 4643, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_294 :
    b6rsm_02aba_evBoxOk 4 ⟨4643, 4659, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_295 :
    b6rsm_02aba_evBoxOk 4 ⟨4659, 4675, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_296 :
    b6rsm_02aba_evBoxOk 4 ⟨4675, 4691, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_297 :
    b6rsm_02aba_evBoxOk 4 ⟨4691, 4707, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_298 :
    b6rsm_02aba_evBoxOk 4 ⟨4707, 4723, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_299 :
    b6rsm_02aba_evBoxOk 4 ⟨4723, 4739, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_300 :
    b6rsm_02aba_evBoxOk 4 ⟨4739, 4755, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_301 :
    b6rsm_02aba_evBoxOk 4 ⟨4755, 4771, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_302 :
    b6rsm_02aba_evBoxOk 4 ⟨4771, 4787, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_303 :
    b6rsm_02aba_evBoxOk 4 ⟨4787, 4803, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_304 :
    b6rsm_02aba_evBoxOk 4 ⟨4803, 4819, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_305 :
    b6rsm_02aba_evBoxOk 4 ⟨4819, 4835, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_306 :
    b6rsm_02aba_evBoxOk 4 ⟨4835, 4851, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_307 :
    b6rsm_02aba_evBoxOk 4 ⟨4851, 4867, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_308 :
    b6rsm_02aba_evBoxOk 4 ⟨4867, 4883, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_309 :
    b6rsm_02aba_evBoxOk 4 ⟨4883, 4899, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_310 :
    b6rsm_02aba_evBoxOk 4 ⟨4899, 4915, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_311 :
    b6rsm_02aba_evBoxOk 4 ⟨4915, 4931, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_312 :
    b6rsm_02aba_evBoxOk 4 ⟨4931, 4947, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_313 :
    b6rsm_02aba_evBoxOk 4 ⟨4947, 4963, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_314 :
    b6rsm_02aba_evBoxOk 4 ⟨4963, 4979, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_315 :
    b6rsm_02aba_evBoxOk 4 ⟨4979, 4995, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_316 :
    b6rsm_02aba_evBoxOk 4 ⟨4995, 5003, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_317 :
    b6rsm_02aba_evBoxOk 4 ⟨5003, 5011, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_318 :
    b6rsm_02aba_evBoxOk 4 ⟨5011, 5019, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_319 :
    b6rsm_02aba_evBoxOk 4 ⟨5019, 5027, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_320 :
    b6rsm_02aba_evBoxOk 4 ⟨5027, 5035, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_321 :
    b6rsm_02aba_evBoxOk 4 ⟨5035, 5043, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_322 :
    b6rsm_02aba_evBoxOk 4 ⟨5043, 5051, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_323 :
    b6rsm_02aba_evBoxOk 4 ⟨5051, 5059, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_324 :
    b6rsm_02aba_evBoxOk 4 ⟨5059, 5067, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_325 :
    b6rsm_02aba_evBoxOk 4 ⟨5067, 5075, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_326 :
    b6rsm_02aba_evBoxOk 4 ⟨5075, 5083, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_327 :
    b6rsm_02aba_evBoxOk 4 ⟨5083, 5091, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_328 :
    b6rsm_02aba_evBoxOk 4 ⟨5091, 5099, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_329 :
    b6rsm_02aba_evBoxOk 4 ⟨5099, 5107, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_330 :
    b6rsm_02aba_evBoxOk 4 ⟨5107, 5115, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_331 :
    b6rsm_02aba_evBoxOk 4 ⟨5115, 5123, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_332 :
    b6rsm_02aba_evBoxOk 4 ⟨5123, 5131, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_333 :
    b6rsm_02aba_evBoxOk 4 ⟨5131, 5139, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_334 :
    b6rsm_02aba_evBoxOk 4 ⟨5139, 5147, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_335 :
    b6rsm_02aba_evBoxOk 4 ⟨5147, 5155, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_336 :
    b6rsm_02aba_evBoxOk 4 ⟨5155, 5163, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_337 :
    b6rsm_02aba_evBoxOk 4 ⟨5163, 5171, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_338 :
    b6rsm_02aba_evBoxOk 4 ⟨5171, 5179, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_339 :
    b6rsm_02aba_evBoxOk 4 ⟨5179, 5187, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_340 :
    b6rsm_02aba_evBoxOk 4 ⟨5187, 5195, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_341 :
    b6rsm_02aba_evBoxOk 4 ⟨5195, 5203, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_342 :
    b6rsm_02aba_evBoxOk 4 ⟨5203, 5211, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_343 :
    b6rsm_02aba_evBoxOk 4 ⟨5211, 5219, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_344 :
    b6rsm_02aba_evBoxOk 4 ⟨5219, 5227, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_345 :
    b6rsm_02aba_evBoxOk 4 ⟨5227, 5235, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_346 :
    b6rsm_02aba_evBoxOk 4 ⟨5235, 5243, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_347 :
    b6rsm_02aba_evBoxOk 4 ⟨5243, 5251, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_348 :
    b6rsm_02aba_evBoxOk 4 ⟨5251, 5259, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_349 :
    b6rsm_02aba_evBoxOk 4 ⟨5259, 5267, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_350 :
    b6rsm_02aba_evBoxOk 4 ⟨5267, 5275, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_351 :
    b6rsm_02aba_evBoxOk 4 ⟨5275, 5283, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_352 :
    b6rsm_02aba_evBoxOk 4 ⟨5283, 5291, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_353 :
    b6rsm_02aba_evBoxOk 4 ⟨5291, 5299, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_354 :
    b6rsm_02aba_evBoxOk 4 ⟨5299, 5307, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_355 :
    b6rsm_02aba_evBoxOk 4 ⟨5307, 5315, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_356 :
    b6rsm_02aba_evBoxOk 4 ⟨5315, 5323, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_357 :
    b6rsm_02aba_evBoxOk 4 ⟨5323, 5331, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_358 :
    b6rsm_02aba_evBoxOk 4 ⟨5331, 5339, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_359 :
    b6rsm_02aba_evBoxOk 4 ⟨5339, 5347, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_360 :
    b6rsm_02aba_evBoxOk 4 ⟨5347, 5355, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_361 :
    b6rsm_02aba_evBoxOk 4 ⟨5355, 5363, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_362 :
    b6rsm_02aba_evBoxOk 4 ⟨5363, 5371, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_363 :
    b6rsm_02aba_evBoxOk 4 ⟨5371, 5379, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_364 :
    b6rsm_02aba_evBoxOk 4 ⟨5379, 5387, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_365 :
    b6rsm_02aba_evBoxOk 4 ⟨5387, 5395, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_366 :
    b6rsm_02aba_evBoxOk 4 ⟨5395, 5403, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_367 :
    b6rsm_02aba_evBoxOk 4 ⟨5403, 5411, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_368 :
    b6rsm_02aba_evBoxOk 4 ⟨5411, 5419, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_369 :
    b6rsm_02aba_evBoxOk 4 ⟨5419, 5427, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_370 :
    b6rsm_02aba_evBoxOk 4 ⟨5427, 5435, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_371 :
    b6rsm_02aba_evBoxOk 4 ⟨5435, 5443, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_372 :
    b6rsm_02aba_evBoxOk 4 ⟨5443, 5451, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_373 :
    b6rsm_02aba_evBoxOk 4 ⟨5451, 5459, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_374 :
    b6rsm_02aba_evBoxOk 4 ⟨5459, 5467, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_375 :
    b6rsm_02aba_evBoxOk 4 ⟨5467, 5475, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_376 :
    b6rsm_02aba_evBoxOk 4 ⟨5475, 5491, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_377 :
    b6rsm_02aba_evBoxOk 4 ⟨5491, 5507, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_378 :
    b6rsm_02aba_evBoxOk 4 ⟨5507, 5523, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_379 :
    b6rsm_02aba_evBoxOk 4 ⟨5523, 5539, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_380 :
    b6rsm_02aba_evBoxOk 4 ⟨5539, 5555, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_381 :
    b6rsm_02aba_evBoxOk 4 ⟨5555, 5571, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_382 :
    b6rsm_02aba_evBoxOk 4 ⟨5571, 5587, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_383 :
    b6rsm_02aba_evBoxOk 4 ⟨5587, 5603, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_384 :
    b6rsm_02aba_evBoxOk 4 ⟨5603, 5619, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_385 :
    b6rsm_02aba_evBoxOk 4 ⟨5619, 5635, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_386 :
    b6rsm_02aba_evBoxOk 4 ⟨5635, 5651, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_387 :
    b6rsm_02aba_evBoxOk 4 ⟨5651, 5667, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_388 :
    b6rsm_02aba_evBoxOk 4 ⟨5667, 5683, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_389 :
    b6rsm_02aba_evBoxOk 4 ⟨5683, 5699, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_390 :
    b6rsm_02aba_evBoxOk 4 ⟨5699, 5715, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_391 :
    b6rsm_02aba_evBoxOk 4 ⟨5715, 5731, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_392 :
    b6rsm_02aba_evBoxOk 4 ⟨5731, 5747, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_393 :
    b6rsm_02aba_evBoxOk 4 ⟨5747, 5763, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_394 :
    b6rsm_02aba_evBoxOk 4 ⟨5763, 5779, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_395 :
    b6rsm_02aba_evBoxOk 4 ⟨5779, 5795, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_396 :
    b6rsm_02aba_evBoxOk 4 ⟨5795, 5811, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_397 :
    b6rsm_02aba_evBoxOk 4 ⟨5811, 5843, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_398 :
    b6rsm_02aba_evBoxOk 4 ⟨5843, 5875, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_399 :
    b6rsm_02aba_evBoxOk 4 ⟨5875, 5907, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_400 :
    b6rsm_02aba_evBoxOk 4 ⟨5907, 5939, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_401 :
    b6rsm_02aba_evBoxOk 4 ⟨5939, 5971, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_402 :
    b6rsm_02aba_evBoxOk 4 ⟨5971, 6003, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_403 :
    b6rsm_02aba_evBoxOk 4 ⟨6003, 6035, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_404 :
    b6rsm_02aba_evBoxOk 4 ⟨6035, 6067, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_405 :
    b6rsm_02aba_evBoxOk 4 ⟨6067, 6099, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_406 :
    b6rsm_02aba_evBoxOk 4 ⟨6099, 6131, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_407 :
    b6rsm_02aba_evBoxOk 4 ⟨6131, 6163, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_408 :
    b6rsm_02aba_evBoxOk 4 ⟨6163, 6195, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_409 :
    b6rsm_02aba_evBoxOk 4 ⟨6195, 6227, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_410 :
    b6rsm_02aba_evBoxOk 4 ⟨6227, 6259, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_411 :
    b6rsm_02aba_evBoxOk 4 ⟨6259, 6291, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_412 :
    b6rsm_02aba_evBoxOk 4 ⟨6291, 6323, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_413 :
    b6rsm_02aba_evBoxOk 4 ⟨6323, 6355, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_414 :
    b6rsm_02aba_evBoxOk 4 ⟨6355, 6387, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_415 :
    b6rsm_02aba_evBoxOk 4 ⟨6387, 6419, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_416 :
    b6rsm_02aba_evBoxOk 4 ⟨6419, 6483, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_417 :
    b6rsm_02aba_evBoxOk 4 ⟨6483, 6547, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_418 :
    b6rsm_02aba_evBoxOk 4 ⟨6547, 6611, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_419 :
    b6rsm_02aba_evBoxOk 4 ⟨6611, 6675, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_420 :
    b6rsm_02aba_evBoxOk 4 ⟨6675, 6739, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_421 :
    b6rsm_02aba_evBoxOk 4 ⟨6739, 6803, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_422 :
    b6rsm_02aba_evBoxOk 4 ⟨6803, 6867, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_423 :
    b6rsm_02aba_evBoxOk 4 ⟨6867, 6931, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_424 :
    b6rsm_02aba_evBoxOk 4 ⟨6931, 6995, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_425 :
    b6rsm_02aba_evBoxOk 4 ⟨6995, 7059, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_426 :
    b6rsm_02aba_evBoxOk 4 ⟨7059, 7123, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_427 :
    b6rsm_02aba_evBoxOk 4 ⟨7123, 7187, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_428 :
    b6rsm_02aba_evBoxOk 4 ⟨7187, 7251, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_429 :
    b6rsm_02aba_evBoxOk 4 ⟨7251, 7315, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_430 :
    b6rsm_02aba_evBoxOk 4 ⟨7315, 7379, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_431 :
    b6rsm_02aba_evBoxOk 4 ⟨7379, 7443, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_432 :
    b6rsm_02aba_evBoxOk 4 ⟨7443, 7507, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_433 :
    b6rsm_02aba_evBoxOk 4 ⟨7507, 7571, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_434 :
    b6rsm_02aba_evBoxOk 4 ⟨7571, 7635, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_435 :
    b6rsm_02aba_evBoxOk 4 ⟨7635, 7763, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_436 :
    b6rsm_02aba_evBoxOk 4 ⟨7763, 7891, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_437 :
    b6rsm_02aba_evBoxOk 4 ⟨7891, 8019, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_438 :
    b6rsm_02aba_evBoxOk 4 ⟨8019, 8147, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_439 :
    b6rsm_02aba_evBoxOk 4 ⟨8147, 8275, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_440 :
    b6rsm_02aba_evBoxOk 4 ⟨8275, 8403, 512, 16, 5, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_441 :
    b6rsm_02aba_evBoxOk 4 ⟨8403, 8531, 512, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_442 :
    b6rsm_02aba_evBoxOk 4 ⟨8531, 8659, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_443 :
    b6rsm_02aba_evBoxOk 4 ⟨8659, 8787, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_444 :
    b6rsm_02aba_evBoxOk 4 ⟨8787, 8915, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_445 :
    b6rsm_02aba_evBoxOk 4 ⟨8915, 9043, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_446 :
    b6rsm_02aba_evBoxOk 4 ⟨9043, 9171, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_447 :
    b6rsm_02aba_evBoxOk 4 ⟨9171, 9299, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_448 :
    b6rsm_02aba_evBoxOk 4 ⟨9299, 9427, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_449 :
    b6rsm_02aba_evBoxOk 4 ⟨9427, 9555, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_450 :
    b6rsm_02aba_evBoxOk 4 ⟨9555, 9683, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_451 :
    b6rsm_02aba_evBoxOk 4 ⟨9683, 9811, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_452 :
    b6rsm_02aba_evBoxOk 4 ⟨9811, 9939, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_453 :
    b6rsm_02aba_evBoxOk 4 ⟨9939, 10067, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_454 :
    b6rsm_02aba_evBoxOk 4 ⟨10067, 10323, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_455 :
    b6rsm_02aba_evBoxOk 4 ⟨10323, 10579, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_456 :
    b6rsm_02aba_evBoxOk 4 ⟨10579, 10835, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_457 :
    b6rsm_02aba_evBoxOk 4 ⟨10835, 11091, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_458 :
    b6rsm_02aba_evBoxOk 4 ⟨11091, 11347, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_459 :
    b6rsm_02aba_evBoxOk 4 ⟨11347, 11603, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_460 :
    b6rsm_02aba_evBoxOk 4 ⟨11603, 11859, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_461 :
    b6rsm_02aba_evBoxOk 4 ⟨11859, 12115, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_462 :
    b6rsm_02aba_evBoxOk 4 ⟨12115, 12371, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_463 :
    b6rsm_02aba_evBoxOk 4 ⟨12371, 12627, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_464 :
    b6rsm_02aba_evBoxOk 4 ⟨12627, 12883, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_465 :
    b6rsm_02aba_evBoxOk 4 ⟨12883, 13139, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_466 :
    b6rsm_02aba_evBoxOk 4 ⟨13139, 13395, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_467 :
    b6rsm_02aba_evBoxOk 4 ⟨13395, 13651, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_468 :
    b6rsm_02aba_evBoxOk 4 ⟨13651, 13907, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_469 :
    b6rsm_02aba_evBoxOk 4 ⟨13907, 14163, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_470 :
    b6rsm_02aba_evBoxOk 4 ⟨14163, 14419, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_471 :
    b6rsm_02aba_evBoxOk 4 ⟨14419, 14675, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_472 :
    b6rsm_02aba_evBoxOk 4 ⟨14675, 14931, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_473 :
    b6rsm_02aba_evBoxOk 4 ⟨14931, 15443, 512, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_474 :
    b6rsm_02aba_evBoxOk 4 ⟨15443, 15955, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_475 :
    b6rsm_02aba_evBoxOk 4 ⟨15955, 16467, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_476 :
    b6rsm_02aba_evBoxOk 4 ⟨16467, 16979, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_477 :
    b6rsm_02aba_evBoxOk 4 ⟨16979, 17491, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_478 :
    b6rsm_02aba_evBoxOk 4 ⟨17491, 18003, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_479 :
    b6rsm_02aba_evBoxOk 4 ⟨18003, 18515, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_480 :
    b6rsm_02aba_evBoxOk 4 ⟨18515, 19027, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_481 :
    b6rsm_02aba_evBoxOk 4 ⟨19027, 19539, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_482 :
    b6rsm_02aba_evBoxOk 4 ⟨19539, 20051, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_483 :
    b6rsm_02aba_evBoxOk 4 ⟨20051, 20563, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_484 :
    b6rsm_02aba_evBoxOk 4 ⟨20563, 21075, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_485 :
    b6rsm_02aba_evBoxOk 4 ⟨21075, 21587, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_486 :
    b6rsm_02aba_evBoxOk 4 ⟨21587, 22099, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_487 :
    b6rsm_02aba_evBoxOk 4 ⟨22099, 22611, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_488 :
    b6rsm_02aba_evBoxOk 4 ⟨22611, 23123, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_489 :
    b6rsm_02aba_evBoxOk 4 ⟨23123, 23635, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_490 :
    b6rsm_02aba_evBoxOk 4 ⟨47270, 48211, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_491 :
    b6rsm_02aba_evBoxOk 4 ⟨48211, 49152, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02aba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      2911 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      5 1 (b6rsm_02aba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_59 <|
  hr
private theorem b6rsm_02aba_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      3395 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      2911 512 (b6rsm_02aba_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_119 <|
  hr
private theorem b6rsm_02aba_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      3879 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      3395 512 (b6rsm_02aba_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_179 <|
  hr
private theorem b6rsm_02aba_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      4171 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      3879 512 (b6rsm_02aba_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_239 <|
  hr
private theorem b6rsm_02aba_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      4739 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      4171 512 (b6rsm_02aba_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_299 <|
  hr
private theorem b6rsm_02aba_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      5347 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      4739 512 (b6rsm_02aba_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_359 <|
  hr
private theorem b6rsm_02aba_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      6675 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      5347 512 (b6rsm_02aba_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_419 <|
  hr
private theorem b6rsm_02aba_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      18515 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      6675 512 (b6rsm_02aba_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_479 <|
  hr
private theorem b6rsm_02aba_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      18515 512 b6rsm_02aba_ev4_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02aba_ev4_491 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6rsm_02aba_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02aba_m11 b6rsm_02aba_m12 b6rsm_02aba_m22
      b6rsm_02aba_m11Col b6rsm_02aba_m12Col b6rsm_02aba_m22Col
      b6rsm_02aba_hsI b6rsm_02aba_hσI b6rsm_02aba_heI
      4 48 1
      5 1 b6rsm_02aba_ev4_boxes = true :=
  b6rsm_02aba_ev4_ok_s0 <|
  b6rsm_02aba_ev4_ok_s1 <|
  b6rsm_02aba_ev4_ok_s2 <|
  b6rsm_02aba_ev4_ok_s3 <|
  b6rsm_02aba_ev4_ok_s4 <|
  b6rsm_02aba_ev4_ok_s5 <|
  b6rsm_02aba_ev4_ok_s6 <|
  b6rsm_02aba_ev4_ok_s7 <|
  b6rsm_02aba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
