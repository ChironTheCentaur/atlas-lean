/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2aCore

/-!
# Single Spin Chunk 3 for `[0.502625, 0.5028125] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS1rem2a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2a_sp8_0 :
    ltS1rem2a_boxOk 8 ⟨2304, 2305, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_1 :
    ltS1rem2a_boxOk 8 ⟨2305, 2307, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_2 :
    ltS1rem2a_boxOk 8 ⟨2307, 2309, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_3 :
    ltS1rem2a_boxOk 8 ⟨2309, 2311, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_4 :
    ltS1rem2a_boxOk 8 ⟨2311, 2313, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_5 :
    ltS1rem2a_boxOk 8 ⟨2313, 2315, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_6 :
    ltS1rem2a_boxOk 8 ⟨2315, 2317, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_7 :
    ltS1rem2a_boxOk 8 ⟨2317, 2319, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_8 :
    ltS1rem2a_boxOk 8 ⟨2319, 2321, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_9 :
    ltS1rem2a_boxOk 8 ⟨2321, 2323, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_10 :
    ltS1rem2a_boxOk 8 ⟨2323, 2325, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_11 :
    ltS1rem2a_boxOk 8 ⟨2325, 2327, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_12 :
    ltS1rem2a_boxOk 8 ⟨2327, 2329, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_13 :
    ltS1rem2a_boxOk 8 ⟨2329, 2333, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_14 :
    ltS1rem2a_boxOk 8 ⟨2333, 2337, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_15 :
    ltS1rem2a_boxOk 8 ⟨2337, 2341, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_16 :
    ltS1rem2a_boxOk 8 ⟨2341, 2345, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_17 :
    ltS1rem2a_boxOk 8 ⟨2345, 2349, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_18 :
    ltS1rem2a_boxOk 8 ⟨2349, 2353, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_19 :
    ltS1rem2a_boxOk 8 ⟨2353, 2357, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_20 :
    ltS1rem2a_boxOk 8 ⟨2357, 2361, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_21 :
    ltS1rem2a_boxOk 8 ⟨2361, 2365, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_22 :
    ltS1rem2a_boxOk 8 ⟨2365, 2369, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_23 :
    ltS1rem2a_boxOk 8 ⟨2369, 2373, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_24 :
    ltS1rem2a_boxOk 8 ⟨2373, 2377, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_25 :
    ltS1rem2a_boxOk 8 ⟨2377, 2381, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_26 :
    ltS1rem2a_boxOk 8 ⟨2381, 2385, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_27 :
    ltS1rem2a_boxOk 8 ⟨2385, 2393, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_28 :
    ltS1rem2a_boxOk 8 ⟨2393, 2401, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_29 :
    ltS1rem2a_boxOk 8 ⟨2401, 2409, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_30 :
    ltS1rem2a_boxOk 8 ⟨2409, 2417, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_31 :
    ltS1rem2a_boxOk 8 ⟨2417, 2425, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_32 :
    ltS1rem2a_boxOk 8 ⟨2425, 2433, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_33 :
    ltS1rem2a_boxOk 8 ⟨2433, 2441, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_34 :
    ltS1rem2a_boxOk 8 ⟨2441, 2449, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_35 :
    ltS1rem2a_boxOk 8 ⟨2449, 2457, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_36 :
    ltS1rem2a_boxOk 8 ⟨2457, 2465, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_37 :
    ltS1rem2a_boxOk 8 ⟨2465, 2473, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_38 :
    ltS1rem2a_boxOk 8 ⟨2473, 2481, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_39 :
    ltS1rem2a_boxOk 8 ⟨2481, 2489, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_40 :
    ltS1rem2a_boxOk 8 ⟨2489, 2497, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_41 :
    ltS1rem2a_boxOk 8 ⟨2497, 2505, 256, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_42 :
    ltS1rem2a_boxOk 8 ⟨2505, 2521, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_43 :
    ltS1rem2a_boxOk 8 ⟨2521, 2537, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_44 :
    ltS1rem2a_boxOk 8 ⟨2537, 2553, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_45 :
    ltS1rem2a_boxOk 8 ⟨2553, 2569, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_46 :
    ltS1rem2a_boxOk 8 ⟨2569, 2585, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_47 :
    ltS1rem2a_boxOk 8 ⟨2585, 2601, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_48 :
    ltS1rem2a_boxOk 8 ⟨2601, 2617, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_49 :
    ltS1rem2a_boxOk 8 ⟨2617, 2633, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_50 :
    ltS1rem2a_boxOk 8 ⟨2633, 2649, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_51 :
    ltS1rem2a_boxOk 8 ⟨2649, 2665, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_52 :
    ltS1rem2a_boxOk 8 ⟨2665, 2681, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_53 :
    ltS1rem2a_boxOk 8 ⟨2681, 2697, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_54 :
    ltS1rem2a_boxOk 8 ⟨2697, 2713, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_55 :
    ltS1rem2a_boxOk 8 ⟨2713, 2729, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_56 :
    ltS1rem2a_boxOk 8 ⟨2729, 2745, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_57 :
    ltS1rem2a_boxOk 8 ⟨2745, 2761, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_58 :
    ltS1rem2a_boxOk 8 ⟨2761, 2793, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_59 :
    ltS1rem2a_boxOk 8 ⟨2793, 2825, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_60 :
    ltS1rem2a_boxOk 8 ⟨2825, 2857, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_61 :
    ltS1rem2a_boxOk 8 ⟨2857, 2889, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_62 :
    ltS1rem2a_boxOk 8 ⟨2889, 2921, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_63 :
    ltS1rem2a_boxOk 8 ⟨2921, 2953, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_64 :
    ltS1rem2a_boxOk 8 ⟨2953, 2985, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_65 :
    ltS1rem2a_boxOk 8 ⟨2985, 3017, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_66 :
    ltS1rem2a_boxOk 8 ⟨3017, 3049, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_67 :
    ltS1rem2a_boxOk 8 ⟨3049, 3081, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_68 :
    ltS1rem2a_boxOk 8 ⟨3081, 3113, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_69 :
    ltS1rem2a_boxOk 8 ⟨3113, 3145, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_70 :
    ltS1rem2a_boxOk 8 ⟨3145, 3177, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_71 :
    ltS1rem2a_boxOk 8 ⟨3177, 3209, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_72 :
    ltS1rem2a_boxOk 8 ⟨3209, 3241, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_73 :
    ltS1rem2a_boxOk 8 ⟨3241, 3273, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_74 :
    ltS1rem2a_boxOk 8 ⟨3273, 3337, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_75 :
    ltS1rem2a_boxOk 8 ⟨3337, 3401, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_76 :
    ltS1rem2a_boxOk 8 ⟨3401, 3465, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_77 :
    ltS1rem2a_boxOk 8 ⟨3465, 3529, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_78 :
    ltS1rem2a_boxOk 8 ⟨3529, 3593, 256, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_79 :
    ltS1rem2a_boxOk 8 ⟨3593, 3657, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_80 :
    ltS1rem2a_boxOk 8 ⟨3657, 3721, 256, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_81 :
    ltS1rem2a_boxOk 8 ⟨3721, 3785, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_82 :
    ltS1rem2a_boxOk 8 ⟨3785, 3849, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_83 :
    ltS1rem2a_boxOk 8 ⟨3849, 3913, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_84 :
    ltS1rem2a_boxOk 8 ⟨3913, 3977, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_85 :
    ltS1rem2a_boxOk 8 ⟨3977, 4041, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_86 :
    ltS1rem2a_boxOk 8 ⟨4041, 4105, 256, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_87 :
    ltS1rem2a_boxOk 8 ⟨4105, 4233, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_88 :
    ltS1rem2a_boxOk 8 ⟨4233, 4361, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_89 :
    ltS1rem2a_boxOk 8 ⟨4361, 4489, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_90 :
    ltS1rem2a_boxOk 8 ⟨4489, 4617, 256, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_91 :
    ltS1rem2a_boxOk 8 ⟨4617, 4745, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_92 :
    ltS1rem2a_boxOk 8 ⟨4745, 4873, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_93 :
    ltS1rem2a_boxOk 8 ⟨4873, 5001, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_94 :
    ltS1rem2a_boxOk 8 ⟨5001, 5129, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_95 :
    ltS1rem2a_boxOk 8 ⟨5129, 5257, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_96 :
    ltS1rem2a_boxOk 8 ⟨5257, 5385, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_97 :
    ltS1rem2a_boxOk 8 ⟨5385, 5513, 256, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_98 :
    ltS1rem2a_boxOk 8 ⟨5513, 5769, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_99 :
    ltS1rem2a_boxOk 8 ⟨5769, 6025, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_100 :
    ltS1rem2a_boxOk 8 ⟨6025, 6281, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_101 :
    ltS1rem2a_boxOk 8 ⟨6281, 6537, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_102 :
    ltS1rem2a_boxOk 8 ⟨6537, 6793, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_103 :
    ltS1rem2a_boxOk 8 ⟨6793, 7049, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_104 :
    ltS1rem2a_boxOk 8 ⟨7049, 7305, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_105 :
    ltS1rem2a_boxOk 8 ⟨7305, 7561, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_106 :
    ltS1rem2a_boxOk 8 ⟨7561, 7817, 256, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_107 :
    ltS1rem2a_boxOk 8 ⟨7817, 8073, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_108 :
    ltS1rem2a_boxOk 8 ⟨8073, 8585, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_109 :
    ltS1rem2a_boxOk 8 ⟨8585, 9097, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_110 :
    ltS1rem2a_boxOk 8 ⟨9097, 9609, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_111 :
    ltS1rem2a_boxOk 8 ⟨9609, 10121, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_112 :
    ltS1rem2a_boxOk 8 ⟨10121, 10633, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_113 :
    ltS1rem2a_boxOk 8 ⟨10633, 11145, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_114 :
    ltS1rem2a_boxOk 8 ⟨11145, 11657, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_115 :
    ltS1rem2a_boxOk 8 ⟨11657, 12169, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_116 :
    ltS1rem2a_boxOk 8 ⟨12169, 12681, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_117 :
    ltS1rem2a_boxOk 8 ⟨12681, 13705, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_118 :
    ltS1rem2a_boxOk 8 ⟨27410, 29065, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_119 :
    ltS1rem2a_boxOk 8 ⟨29065, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      8 60 1
      2825 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      8 60 1
      9 1 (ltS1rem2a_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_59 <|
  hr
private theorem ltS1rem2a_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      8 60 1
      2825 256 ltS1rem2a_sp8_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp8_119 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem2a_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      8 60 1
      9 1 ltS1rem2a_sp8_boxes = true :=
  ltS1rem2a_sp8_ok_s0 <|
  ltS1rem2a_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
