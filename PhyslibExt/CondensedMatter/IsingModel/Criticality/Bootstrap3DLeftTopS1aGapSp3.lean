/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapCore

/-!
# Single Spin Chunk 3 for `[0.5005, 0.501125] (Δ_ε ≥ 1.0897)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS1aGap` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1aGap_sp8_0 :
    ltS1aGap_boxOk 8 ⟨2304, 2305, 256, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_1 :
    ltS1aGap_boxOk 8 ⟨2305, 2306, 256, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_2 :
    ltS1aGap_boxOk 8 ⟨2306, 2307, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_3 :
    ltS1aGap_boxOk 8 ⟨2307, 2309, 256, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_4 :
    ltS1aGap_boxOk 8 ⟨2309, 2311, 256, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_5 :
    ltS1aGap_boxOk 8 ⟨2311, 2313, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_6 :
    ltS1aGap_boxOk 8 ⟨2313, 2315, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_7 :
    ltS1aGap_boxOk 8 ⟨2315, 2317, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_8 :
    ltS1aGap_boxOk 8 ⟨2317, 2319, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_9 :
    ltS1aGap_boxOk 8 ⟨2319, 2321, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_10 :
    ltS1aGap_boxOk 8 ⟨2321, 2325, 256, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_11 :
    ltS1aGap_boxOk 8 ⟨2325, 2329, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_12 :
    ltS1aGap_boxOk 8 ⟨2329, 2333, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_13 :
    ltS1aGap_boxOk 8 ⟨2333, 2337, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_14 :
    ltS1aGap_boxOk 8 ⟨2337, 2341, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_15 :
    ltS1aGap_boxOk 8 ⟨2341, 2345, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_16 :
    ltS1aGap_boxOk 8 ⟨2345, 2349, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_17 :
    ltS1aGap_boxOk 8 ⟨2349, 2353, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_18 :
    ltS1aGap_boxOk 8 ⟨2353, 2357, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_19 :
    ltS1aGap_boxOk 8 ⟨2357, 2361, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_20 :
    ltS1aGap_boxOk 8 ⟨2361, 2369, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_21 :
    ltS1aGap_boxOk 8 ⟨2369, 2377, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_22 :
    ltS1aGap_boxOk 8 ⟨2377, 2385, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_23 :
    ltS1aGap_boxOk 8 ⟨2385, 2393, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_24 :
    ltS1aGap_boxOk 8 ⟨2393, 2401, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_25 :
    ltS1aGap_boxOk 8 ⟨2401, 2409, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_26 :
    ltS1aGap_boxOk 8 ⟨2409, 2417, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_27 :
    ltS1aGap_boxOk 8 ⟨2417, 2425, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_28 :
    ltS1aGap_boxOk 8 ⟨2425, 2433, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_29 :
    ltS1aGap_boxOk 8 ⟨2433, 2441, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_30 :
    ltS1aGap_boxOk 8 ⟨2441, 2449, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_31 :
    ltS1aGap_boxOk 8 ⟨2449, 2457, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_32 :
    ltS1aGap_boxOk 8 ⟨2457, 2465, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_33 :
    ltS1aGap_boxOk 8 ⟨2465, 2473, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_34 :
    ltS1aGap_boxOk 8 ⟨2473, 2481, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_35 :
    ltS1aGap_boxOk 8 ⟨2481, 2489, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_36 :
    ltS1aGap_boxOk 8 ⟨2489, 2497, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_37 :
    ltS1aGap_boxOk 8 ⟨2497, 2505, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_38 :
    ltS1aGap_boxOk 8 ⟨2505, 2521, 256, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_39 :
    ltS1aGap_boxOk 8 ⟨2521, 2537, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_40 :
    ltS1aGap_boxOk 8 ⟨2537, 2553, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_41 :
    ltS1aGap_boxOk 8 ⟨2553, 2569, 256, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_42 :
    ltS1aGap_boxOk 8 ⟨2569, 2585, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_43 :
    ltS1aGap_boxOk 8 ⟨2585, 2601, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_44 :
    ltS1aGap_boxOk 8 ⟨2601, 2617, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_45 :
    ltS1aGap_boxOk 8 ⟨2617, 2633, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_46 :
    ltS1aGap_boxOk 8 ⟨2633, 2649, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_47 :
    ltS1aGap_boxOk 8 ⟨2649, 2665, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_48 :
    ltS1aGap_boxOk 8 ⟨2665, 2681, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_49 :
    ltS1aGap_boxOk 8 ⟨2681, 2697, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_50 :
    ltS1aGap_boxOk 8 ⟨2697, 2713, 256, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_51 :
    ltS1aGap_boxOk 8 ⟨2713, 2729, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_52 :
    ltS1aGap_boxOk 8 ⟨2729, 2745, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_53 :
    ltS1aGap_boxOk 8 ⟨2745, 2761, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_54 :
    ltS1aGap_boxOk 8 ⟨2761, 2777, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_55 :
    ltS1aGap_boxOk 8 ⟨2777, 2793, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_56 :
    ltS1aGap_boxOk 8 ⟨2793, 2809, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_57 :
    ltS1aGap_boxOk 8 ⟨2809, 2825, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_58 :
    ltS1aGap_boxOk 8 ⟨2825, 2841, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_59 :
    ltS1aGap_boxOk 8 ⟨2841, 2857, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_60 :
    ltS1aGap_boxOk 8 ⟨2857, 2873, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_61 :
    ltS1aGap_boxOk 8 ⟨2873, 2889, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_62 :
    ltS1aGap_boxOk 8 ⟨2889, 2905, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_63 :
    ltS1aGap_boxOk 8 ⟨2905, 2921, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_64 :
    ltS1aGap_boxOk 8 ⟨2921, 2937, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_65 :
    ltS1aGap_boxOk 8 ⟨2937, 2953, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_66 :
    ltS1aGap_boxOk 8 ⟨2953, 2969, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_67 :
    ltS1aGap_boxOk 8 ⟨2969, 2985, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_68 :
    ltS1aGap_boxOk 8 ⟨2985, 3001, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_69 :
    ltS1aGap_boxOk 8 ⟨3001, 3017, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_70 :
    ltS1aGap_boxOk 8 ⟨3017, 3033, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_71 :
    ltS1aGap_boxOk 8 ⟨3033, 3049, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_72 :
    ltS1aGap_boxOk 8 ⟨3049, 3065, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_73 :
    ltS1aGap_boxOk 8 ⟨3065, 3081, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_74 :
    ltS1aGap_boxOk 8 ⟨3081, 3097, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_75 :
    ltS1aGap_boxOk 8 ⟨3097, 3113, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_76 :
    ltS1aGap_boxOk 8 ⟨3113, 3129, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_77 :
    ltS1aGap_boxOk 8 ⟨3129, 3145, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_78 :
    ltS1aGap_boxOk 8 ⟨3145, 3177, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_79 :
    ltS1aGap_boxOk 8 ⟨3177, 3209, 256, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_80 :
    ltS1aGap_boxOk 8 ⟨3209, 3241, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_81 :
    ltS1aGap_boxOk 8 ⟨3241, 3273, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_82 :
    ltS1aGap_boxOk 8 ⟨3273, 3305, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_83 :
    ltS1aGap_boxOk 8 ⟨3305, 3337, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_84 :
    ltS1aGap_boxOk 8 ⟨3337, 3369, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_85 :
    ltS1aGap_boxOk 8 ⟨3369, 3401, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_86 :
    ltS1aGap_boxOk 8 ⟨3401, 3433, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_87 :
    ltS1aGap_boxOk 8 ⟨3433, 3465, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_88 :
    ltS1aGap_boxOk 8 ⟨3465, 3497, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_89 :
    ltS1aGap_boxOk 8 ⟨3497, 3529, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_90 :
    ltS1aGap_boxOk 8 ⟨3529, 3561, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_91 :
    ltS1aGap_boxOk 8 ⟨3561, 3593, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_92 :
    ltS1aGap_boxOk 8 ⟨3593, 3625, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_93 :
    ltS1aGap_boxOk 8 ⟨3625, 3689, 256, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_94 :
    ltS1aGap_boxOk 8 ⟨3689, 3753, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_95 :
    ltS1aGap_boxOk 8 ⟨3753, 3817, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_96 :
    ltS1aGap_boxOk 8 ⟨3817, 3881, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_97 :
    ltS1aGap_boxOk 8 ⟨3881, 3945, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_98 :
    ltS1aGap_boxOk 8 ⟨3945, 4009, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_99 :
    ltS1aGap_boxOk 8 ⟨4009, 4073, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_100 :
    ltS1aGap_boxOk 8 ⟨4073, 4137, 256, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_101 :
    ltS1aGap_boxOk 8 ⟨4137, 4201, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_102 :
    ltS1aGap_boxOk 8 ⟨4201, 4265, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_103 :
    ltS1aGap_boxOk 8 ⟨4265, 4329, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_104 :
    ltS1aGap_boxOk 8 ⟨4329, 4393, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_105 :
    ltS1aGap_boxOk 8 ⟨4393, 4521, 256, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_106 :
    ltS1aGap_boxOk 8 ⟨4521, 4649, 256, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_107 :
    ltS1aGap_boxOk 8 ⟨4649, 4777, 256, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_108 :
    ltS1aGap_boxOk 8 ⟨4777, 4905, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_109 :
    ltS1aGap_boxOk 8 ⟨4905, 5033, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_110 :
    ltS1aGap_boxOk 8 ⟨5033, 5161, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_111 :
    ltS1aGap_boxOk 8 ⟨5161, 5289, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_112 :
    ltS1aGap_boxOk 8 ⟨5289, 5417, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_113 :
    ltS1aGap_boxOk 8 ⟨5417, 5545, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_114 :
    ltS1aGap_boxOk 8 ⟨5545, 5673, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_115 :
    ltS1aGap_boxOk 8 ⟨5673, 5929, 256, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_116 :
    ltS1aGap_boxOk 8 ⟨5929, 6185, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_117 :
    ltS1aGap_boxOk 8 ⟨6185, 6441, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_118 :
    ltS1aGap_boxOk 8 ⟨6441, 6697, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_119 :
    ltS1aGap_boxOk 8 ⟨6697, 6953, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_120 :
    ltS1aGap_boxOk 8 ⟨6953, 7209, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_121 :
    ltS1aGap_boxOk 8 ⟨7209, 7465, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_122 :
    ltS1aGap_boxOk 8 ⟨7465, 7721, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_123 :
    ltS1aGap_boxOk 8 ⟨7721, 7977, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_124 :
    ltS1aGap_boxOk 8 ⟨7977, 8233, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_125 :
    ltS1aGap_boxOk 8 ⟨8233, 8745, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_126 :
    ltS1aGap_boxOk 8 ⟨8745, 9257, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_127 :
    ltS1aGap_boxOk 8 ⟨18514, 19497, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_128 :
    ltS1aGap_boxOk 8 ⟨19497, 20480, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      8 40 1
      2857 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      8 40 1
      9 1 (ltS1aGap_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_59 <|
  hr
private theorem ltS1aGap_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      8 40 1
      6953 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      8 40 1
      2857 256 (ltS1aGap_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_119 <|
  hr
private theorem ltS1aGap_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      8 40 1
      6953 256 ltS1aGap_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp8_128 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1aGap_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      8 40 1
      9 1 ltS1aGap_sp8_boxes = true :=
  ltS1aGap_sp8_ok_s0 <|
  ltS1aGap_sp8_ok_s1 <|
  ltS1aGap_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
