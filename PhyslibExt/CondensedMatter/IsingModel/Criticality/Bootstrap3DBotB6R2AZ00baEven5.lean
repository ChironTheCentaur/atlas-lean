/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AZ00baCore

/-!
# Mixed Even Chunk 5 for `[0.5176,0.5177]x[1.39775,1.397875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `b6r2az_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2az_00ba_ev10_0 :
    b6r2az_00ba_evBoxOk 10 ⟨1408, 1409, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_1 :
    b6r2az_00ba_evBoxOk 10 ⟨2818, 2819, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_2 :
    b6r2az_00ba_evBoxOk 10 ⟨2819, 2820, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_3 :
    b6r2az_00ba_evBoxOk 10 ⟨2820, 2821, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_4 :
    b6r2az_00ba_evBoxOk 10 ⟨2821, 2822, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_5 :
    b6r2az_00ba_evBoxOk 10 ⟨2822, 2823, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_6 :
    b6r2az_00ba_evBoxOk 10 ⟨2823, 2825, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_7 :
    b6r2az_00ba_evBoxOk 10 ⟨2825, 2827, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_8 :
    b6r2az_00ba_evBoxOk 10 ⟨2827, 2829, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_9 :
    b6r2az_00ba_evBoxOk 10 ⟨2829, 2833, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_10 :
    b6r2az_00ba_evBoxOk 10 ⟨2833, 2837, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_11 :
    b6r2az_00ba_evBoxOk 10 ⟨2837, 2841, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_12 :
    b6r2az_00ba_evBoxOk 10 ⟨2841, 2845, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_13 :
    b6r2az_00ba_evBoxOk 10 ⟨2845, 2849, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_14 :
    b6r2az_00ba_evBoxOk 10 ⟨2849, 2857, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_15 :
    b6r2az_00ba_evBoxOk 10 ⟨2857, 2865, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_16 :
    b6r2az_00ba_evBoxOk 10 ⟨2865, 2873, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_17 :
    b6r2az_00ba_evBoxOk 10 ⟨2873, 2881, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_18 :
    b6r2az_00ba_evBoxOk 10 ⟨2881, 2889, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_19 :
    b6r2az_00ba_evBoxOk 10 ⟨2889, 2897, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_20 :
    b6r2az_00ba_evBoxOk 10 ⟨2897, 2905, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_21 :
    b6r2az_00ba_evBoxOk 10 ⟨2905, 2913, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_22 :
    b6r2az_00ba_evBoxOk 10 ⟨2913, 2921, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_23 :
    b6r2az_00ba_evBoxOk 10 ⟨2921, 2937, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_24 :
    b6r2az_00ba_evBoxOk 10 ⟨2937, 2953, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_25 :
    b6r2az_00ba_evBoxOk 10 ⟨2953, 2969, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_26 :
    b6r2az_00ba_evBoxOk 10 ⟨2969, 2985, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_27 :
    b6r2az_00ba_evBoxOk 10 ⟨2985, 3001, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_28 :
    b6r2az_00ba_evBoxOk 10 ⟨3001, 3017, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_29 :
    b6r2az_00ba_evBoxOk 10 ⟨3017, 3033, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_30 :
    b6r2az_00ba_evBoxOk 10 ⟨3033, 3049, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_31 :
    b6r2az_00ba_evBoxOk 10 ⟨3049, 3065, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_32 :
    b6r2az_00ba_evBoxOk 10 ⟨3065, 3081, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_33 :
    b6r2az_00ba_evBoxOk 10 ⟨3081, 3097, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_34 :
    b6r2az_00ba_evBoxOk 10 ⟨3097, 3113, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_35 :
    b6r2az_00ba_evBoxOk 10 ⟨3113, 3129, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_36 :
    b6r2az_00ba_evBoxOk 10 ⟨3129, 3145, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_37 :
    b6r2az_00ba_evBoxOk 10 ⟨3145, 3161, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_38 :
    b6r2az_00ba_evBoxOk 10 ⟨3161, 3177, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_39 :
    b6r2az_00ba_evBoxOk 10 ⟨3177, 3193, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_40 :
    b6r2az_00ba_evBoxOk 10 ⟨3193, 3209, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_41 :
    b6r2az_00ba_evBoxOk 10 ⟨3209, 3225, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_42 :
    b6r2az_00ba_evBoxOk 10 ⟨3225, 3241, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_43 :
    b6r2az_00ba_evBoxOk 10 ⟨3241, 3257, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_44 :
    b6r2az_00ba_evBoxOk 10 ⟨3257, 3273, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_45 :
    b6r2az_00ba_evBoxOk 10 ⟨3273, 3289, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_46 :
    b6r2az_00ba_evBoxOk 10 ⟨3289, 3305, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_47 :
    b6r2az_00ba_evBoxOk 10 ⟨3305, 3321, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_48 :
    b6r2az_00ba_evBoxOk 10 ⟨3321, 3337, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_49 :
    b6r2az_00ba_evBoxOk 10 ⟨3337, 3353, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_50 :
    b6r2az_00ba_evBoxOk 10 ⟨3353, 3369, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_51 :
    b6r2az_00ba_evBoxOk 10 ⟨3369, 3385, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_52 :
    b6r2az_00ba_evBoxOk 10 ⟨3385, 3417, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_53 :
    b6r2az_00ba_evBoxOk 10 ⟨3417, 3449, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_54 :
    b6r2az_00ba_evBoxOk 10 ⟨3449, 3481, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_55 :
    b6r2az_00ba_evBoxOk 10 ⟨3481, 3513, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_56 :
    b6r2az_00ba_evBoxOk 10 ⟨3513, 3545, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_57 :
    b6r2az_00ba_evBoxOk 10 ⟨3545, 3577, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_58 :
    b6r2az_00ba_evBoxOk 10 ⟨3577, 3609, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_59 :
    b6r2az_00ba_evBoxOk 10 ⟨3609, 3641, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_60 :
    b6r2az_00ba_evBoxOk 10 ⟨3641, 3673, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_61 :
    b6r2az_00ba_evBoxOk 10 ⟨3673, 3705, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_62 :
    b6r2az_00ba_evBoxOk 10 ⟨3705, 3737, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_63 :
    b6r2az_00ba_evBoxOk 10 ⟨3737, 3769, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_64 :
    b6r2az_00ba_evBoxOk 10 ⟨3769, 3801, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_65 :
    b6r2az_00ba_evBoxOk 10 ⟨3801, 3833, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_66 :
    b6r2az_00ba_evBoxOk 10 ⟨3833, 3865, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_67 :
    b6r2az_00ba_evBoxOk 10 ⟨3865, 3897, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_68 :
    b6r2az_00ba_evBoxOk 10 ⟨3897, 3929, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_69 :
    b6r2az_00ba_evBoxOk 10 ⟨3929, 3961, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_70 :
    b6r2az_00ba_evBoxOk 10 ⟨3961, 3993, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_71 :
    b6r2az_00ba_evBoxOk 10 ⟨3993, 4057, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_72 :
    b6r2az_00ba_evBoxOk 10 ⟨4057, 4121, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_73 :
    b6r2az_00ba_evBoxOk 10 ⟨4121, 4185, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_74 :
    b6r2az_00ba_evBoxOk 10 ⟨4185, 4249, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_75 :
    b6r2az_00ba_evBoxOk 10 ⟨4249, 4313, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_76 :
    b6r2az_00ba_evBoxOk 10 ⟨4313, 4377, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_77 :
    b6r2az_00ba_evBoxOk 10 ⟨4377, 4441, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_78 :
    b6r2az_00ba_evBoxOk 10 ⟨4441, 4505, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_79 :
    b6r2az_00ba_evBoxOk 10 ⟨4505, 4569, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_80 :
    b6r2az_00ba_evBoxOk 10 ⟨4569, 4633, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_81 :
    b6r2az_00ba_evBoxOk 10 ⟨4633, 4697, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_82 :
    b6r2az_00ba_evBoxOk 10 ⟨4697, 4761, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_83 :
    b6r2az_00ba_evBoxOk 10 ⟨4761, 4825, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_84 :
    b6r2az_00ba_evBoxOk 10 ⟨4825, 4889, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_85 :
    b6r2az_00ba_evBoxOk 10 ⟨4889, 4953, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_86 :
    b6r2az_00ba_evBoxOk 10 ⟨4953, 5017, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_87 :
    b6r2az_00ba_evBoxOk 10 ⟨5017, 5081, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_88 :
    b6r2az_00ba_evBoxOk 10 ⟨5081, 5145, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_89 :
    b6r2az_00ba_evBoxOk 10 ⟨5145, 5209, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_90 :
    b6r2az_00ba_evBoxOk 10 ⟨5209, 5273, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_91 :
    b6r2az_00ba_evBoxOk 10 ⟨5273, 5337, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_92 :
    b6r2az_00ba_evBoxOk 10 ⟨5337, 5401, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_93 :
    b6r2az_00ba_evBoxOk 10 ⟨5401, 5465, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_94 :
    b6r2az_00ba_evBoxOk 10 ⟨5465, 5529, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_95 :
    b6r2az_00ba_evBoxOk 10 ⟨5529, 5593, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_96 :
    b6r2az_00ba_evBoxOk 10 ⟨5593, 5657, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_97 :
    b6r2az_00ba_evBoxOk 10 ⟨5657, 5721, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_98 :
    b6r2az_00ba_evBoxOk 10 ⟨5721, 5785, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_99 :
    b6r2az_00ba_evBoxOk 10 ⟨5785, 5849, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_100 :
    b6r2az_00ba_evBoxOk 10 ⟨5849, 5913, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_101 :
    b6r2az_00ba_evBoxOk 10 ⟨5913, 5977, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_102 :
    b6r2az_00ba_evBoxOk 10 ⟨5977, 6041, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_103 :
    b6r2az_00ba_evBoxOk 10 ⟨6041, 6169, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_104 :
    b6r2az_00ba_evBoxOk 10 ⟨6169, 6297, 256, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_105 :
    b6r2az_00ba_evBoxOk 10 ⟨6297, 6425, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_106 :
    b6r2az_00ba_evBoxOk 10 ⟨6425, 6553, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_107 :
    b6r2az_00ba_evBoxOk 10 ⟨6553, 6681, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_108 :
    b6r2az_00ba_evBoxOk 10 ⟨6681, 6809, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_109 :
    b6r2az_00ba_evBoxOk 10 ⟨6809, 6937, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_110 :
    b6r2az_00ba_evBoxOk 10 ⟨6937, 7065, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_111 :
    b6r2az_00ba_evBoxOk 10 ⟨7065, 7193, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_112 :
    b6r2az_00ba_evBoxOk 10 ⟨7193, 7321, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_113 :
    b6r2az_00ba_evBoxOk 10 ⟨7321, 7449, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_114 :
    b6r2az_00ba_evBoxOk 10 ⟨7449, 7577, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_115 :
    b6r2az_00ba_evBoxOk 10 ⟨7577, 7705, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_116 :
    b6r2az_00ba_evBoxOk 10 ⟨7705, 7833, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_117 :
    b6r2az_00ba_evBoxOk 10 ⟨7833, 7961, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_118 :
    b6r2az_00ba_evBoxOk 10 ⟨7961, 8089, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_119 :
    b6r2az_00ba_evBoxOk 10 ⟨8089, 8217, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_120 :
    b6r2az_00ba_evBoxOk 10 ⟨8217, 8473, 256, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_121 :
    b6r2az_00ba_evBoxOk 10 ⟨8473, 8729, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_122 :
    b6r2az_00ba_evBoxOk 10 ⟨8729, 8985, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_123 :
    b6r2az_00ba_evBoxOk 10 ⟨8985, 9241, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_124 :
    b6r2az_00ba_evBoxOk 10 ⟨9241, 9497, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_125 :
    b6r2az_00ba_evBoxOk 10 ⟨9497, 9753, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_126 :
    b6r2az_00ba_evBoxOk 10 ⟨9753, 10009, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_127 :
    b6r2az_00ba_evBoxOk 10 ⟨10009, 10265, 256, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_128 :
    b6r2az_00ba_evBoxOk 10 ⟨10265, 10521, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_129 :
    b6r2az_00ba_evBoxOk 10 ⟨10521, 10777, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_130 :
    b6r2az_00ba_evBoxOk 10 ⟨10777, 11033, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_131 :
    b6r2az_00ba_evBoxOk 10 ⟨11033, 11289, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_132 :
    b6r2az_00ba_evBoxOk 10 ⟨11289, 11545, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_133 :
    b6r2az_00ba_evBoxOk 10 ⟨11545, 11801, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_134 :
    b6r2az_00ba_evBoxOk 10 ⟨23602, 24089, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_135 :
    b6r2az_00ba_evBoxOk 10 ⟨24089, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      10 48 1
      3641 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      10 48 1
      11 1 (b6r2az_00ba_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_59 <|
  hr
private theorem b6r2az_00ba_ev10_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      10 48 1
      8217 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      10 48 1
      3641 256 (b6r2az_00ba_ev10_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_119 <|
  hr
private theorem b6r2az_00ba_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      10 48 1
      8217 256 b6r2az_00ba_ev10_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev10_135 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r2az_00ba_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      10 48 1
      11 1 b6r2az_00ba_ev10_boxes = true :=
  b6r2az_00ba_ev10_ok_s0 <|
  b6r2az_00ba_ev10_ok_s1 <|
  b6r2az_00ba_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
