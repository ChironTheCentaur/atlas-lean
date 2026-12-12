/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Core

/-!
# Single Spin Chunk 5 for `[0.51620, 0.51650] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS64` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS64_sp12_0 :
    ltS64_boxOk 12 ⟨3328, 3329, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_1 :
    ltS64_boxOk 12 ⟨3329, 3331, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_2 :
    ltS64_boxOk 12 ⟨3331, 3333, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_3 :
    ltS64_boxOk 12 ⟨3333, 3335, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_4 :
    ltS64_boxOk 12 ⟨3335, 3337, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_5 :
    ltS64_boxOk 12 ⟨3337, 3339, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_6 :
    ltS64_boxOk 12 ⟨3339, 3341, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_7 :
    ltS64_boxOk 12 ⟨3341, 3343, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_8 :
    ltS64_boxOk 12 ⟨3343, 3345, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_9 :
    ltS64_boxOk 12 ⟨3345, 3349, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_10 :
    ltS64_boxOk 12 ⟨3349, 3353, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_11 :
    ltS64_boxOk 12 ⟨3353, 3357, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_12 :
    ltS64_boxOk 12 ⟨3357, 3361, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_13 :
    ltS64_boxOk 12 ⟨3361, 3365, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_14 :
    ltS64_boxOk 12 ⟨3365, 3369, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_15 :
    ltS64_boxOk 12 ⟨3369, 3373, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_16 :
    ltS64_boxOk 12 ⟨3373, 3377, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_17 :
    ltS64_boxOk 12 ⟨3377, 3381, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_18 :
    ltS64_boxOk 12 ⟨3381, 3385, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_19 :
    ltS64_boxOk 12 ⟨3385, 3389, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_20 :
    ltS64_boxOk 12 ⟨3389, 3393, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_21 :
    ltS64_boxOk 12 ⟨3393, 3397, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_22 :
    ltS64_boxOk 12 ⟨3397, 3401, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_23 :
    ltS64_boxOk 12 ⟨3401, 3405, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_24 :
    ltS64_boxOk 12 ⟨3405, 3409, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_25 :
    ltS64_boxOk 12 ⟨3409, 3413, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_26 :
    ltS64_boxOk 12 ⟨3413, 3417, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_27 :
    ltS64_boxOk 12 ⟨3417, 3421, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_28 :
    ltS64_boxOk 12 ⟨3421, 3425, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_29 :
    ltS64_boxOk 12 ⟨3425, 3433, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_30 :
    ltS64_boxOk 12 ⟨3433, 3441, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_31 :
    ltS64_boxOk 12 ⟨3441, 3449, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_32 :
    ltS64_boxOk 12 ⟨3449, 3457, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_33 :
    ltS64_boxOk 12 ⟨3457, 3465, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_34 :
    ltS64_boxOk 12 ⟨3465, 3473, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_35 :
    ltS64_boxOk 12 ⟨3473, 3481, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_36 :
    ltS64_boxOk 12 ⟨3481, 3489, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_37 :
    ltS64_boxOk 12 ⟨3489, 3497, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_38 :
    ltS64_boxOk 12 ⟨3497, 3505, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_39 :
    ltS64_boxOk 12 ⟨3505, 3513, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_40 :
    ltS64_boxOk 12 ⟨3513, 3521, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_41 :
    ltS64_boxOk 12 ⟨3521, 3529, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_42 :
    ltS64_boxOk 12 ⟨3529, 3537, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_43 :
    ltS64_boxOk 12 ⟨3537, 3545, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_44 :
    ltS64_boxOk 12 ⟨3545, 3553, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_45 :
    ltS64_boxOk 12 ⟨3553, 3561, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_46 :
    ltS64_boxOk 12 ⟨3561, 3569, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_47 :
    ltS64_boxOk 12 ⟨3569, 3577, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_48 :
    ltS64_boxOk 12 ⟨3577, 3585, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_49 :
    ltS64_boxOk 12 ⟨3585, 3593, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_50 :
    ltS64_boxOk 12 ⟨3593, 3601, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_51 :
    ltS64_boxOk 12 ⟨3601, 3609, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_52 :
    ltS64_boxOk 12 ⟨3609, 3617, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_53 :
    ltS64_boxOk 12 ⟨3617, 3625, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_54 :
    ltS64_boxOk 12 ⟨3625, 3633, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_55 :
    ltS64_boxOk 12 ⟨3633, 3649, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_56 :
    ltS64_boxOk 12 ⟨3649, 3665, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_57 :
    ltS64_boxOk 12 ⟨3665, 3681, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_58 :
    ltS64_boxOk 12 ⟨3681, 3697, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_59 :
    ltS64_boxOk 12 ⟨3697, 3713, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_60 :
    ltS64_boxOk 12 ⟨3713, 3729, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_61 :
    ltS64_boxOk 12 ⟨3729, 3745, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_62 :
    ltS64_boxOk 12 ⟨3745, 3761, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_63 :
    ltS64_boxOk 12 ⟨3761, 3777, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_64 :
    ltS64_boxOk 12 ⟨3777, 3793, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_65 :
    ltS64_boxOk 12 ⟨3793, 3809, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_66 :
    ltS64_boxOk 12 ⟨3809, 3825, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_67 :
    ltS64_boxOk 12 ⟨3825, 3841, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_68 :
    ltS64_boxOk 12 ⟨3841, 3857, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_69 :
    ltS64_boxOk 12 ⟨3857, 3873, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_70 :
    ltS64_boxOk 12 ⟨3873, 3889, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_71 :
    ltS64_boxOk 12 ⟨3889, 3905, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_72 :
    ltS64_boxOk 12 ⟨3905, 3921, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_73 :
    ltS64_boxOk 12 ⟨3921, 3937, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_74 :
    ltS64_boxOk 12 ⟨3937, 3953, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_75 :
    ltS64_boxOk 12 ⟨3953, 3985, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_76 :
    ltS64_boxOk 12 ⟨3985, 4017, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_77 :
    ltS64_boxOk 12 ⟨4017, 4049, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_78 :
    ltS64_boxOk 12 ⟨4049, 4081, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_79 :
    ltS64_boxOk 12 ⟨4081, 4113, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_80 :
    ltS64_boxOk 12 ⟨4113, 4145, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_81 :
    ltS64_boxOk 12 ⟨4145, 4177, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_82 :
    ltS64_boxOk 12 ⟨4177, 4209, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_83 :
    ltS64_boxOk 12 ⟨4209, 4241, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_84 :
    ltS64_boxOk 12 ⟨4241, 4273, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_85 :
    ltS64_boxOk 12 ⟨4273, 4305, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_86 :
    ltS64_boxOk 12 ⟨4305, 4337, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_87 :
    ltS64_boxOk 12 ⟨4337, 4369, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_88 :
    ltS64_boxOk 12 ⟨4369, 4401, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_89 :
    ltS64_boxOk 12 ⟨4401, 4433, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_90 :
    ltS64_boxOk 12 ⟨4433, 4465, 256, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_91 :
    ltS64_boxOk 12 ⟨4465, 4529, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_92 :
    ltS64_boxOk 12 ⟨4529, 4593, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_93 :
    ltS64_boxOk 12 ⟨4593, 4657, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_94 :
    ltS64_boxOk 12 ⟨4657, 4721, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_95 :
    ltS64_boxOk 12 ⟨4721, 4785, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_96 :
    ltS64_boxOk 12 ⟨4785, 4849, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_97 :
    ltS64_boxOk 12 ⟨4849, 4913, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_98 :
    ltS64_boxOk 12 ⟨4913, 4977, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_99 :
    ltS64_boxOk 12 ⟨4977, 5041, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_100 :
    ltS64_boxOk 12 ⟨5041, 5105, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_101 :
    ltS64_boxOk 12 ⟨5105, 5169, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_102 :
    ltS64_boxOk 12 ⟨5169, 5233, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_103 :
    ltS64_boxOk 12 ⟨5233, 5297, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_104 :
    ltS64_boxOk 12 ⟨5297, 5361, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_105 :
    ltS64_boxOk 12 ⟨5361, 5489, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_106 :
    ltS64_boxOk 12 ⟨5489, 5617, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_107 :
    ltS64_boxOk 12 ⟨5617, 5745, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_108 :
    ltS64_boxOk 12 ⟨5745, 5873, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_109 :
    ltS64_boxOk 12 ⟨5873, 6001, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_110 :
    ltS64_boxOk 12 ⟨6001, 6129, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_111 :
    ltS64_boxOk 12 ⟨6129, 6257, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_112 :
    ltS64_boxOk 12 ⟨6257, 6385, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_113 :
    ltS64_boxOk 12 ⟨6385, 6513, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_114 :
    ltS64_boxOk 12 ⟨6513, 6641, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_115 :
    ltS64_boxOk 12 ⟨6641, 6769, 256, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_116 :
    ltS64_boxOk 12 ⟨6769, 6897, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_117 :
    ltS64_boxOk 12 ⟨6897, 7025, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_118 :
    ltS64_boxOk 12 ⟨7025, 7153, 256, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_119 :
    ltS64_boxOk 12 ⟨7153, 7409, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_120 :
    ltS64_boxOk 12 ⟨7409, 7665, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_121 :
    ltS64_boxOk 12 ⟨7665, 7921, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_122 :
    ltS64_boxOk 12 ⟨7921, 8177, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_123 :
    ltS64_boxOk 12 ⟨8177, 8433, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_124 :
    ltS64_boxOk 12 ⟨8433, 8689, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_125 :
    ltS64_boxOk 12 ⟨8689, 8945, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_126 :
    ltS64_boxOk 12 ⟨8945, 9201, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_127 :
    ltS64_boxOk 12 ⟨9201, 9457, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_128 :
    ltS64_boxOk 12 ⟨9457, 9713, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_129 :
    ltS64_boxOk 12 ⟨9713, 9969, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_130 :
    ltS64_boxOk 12 ⟨9969, 10225, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_131 :
    ltS64_boxOk 12 ⟨10225, 10481, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_132 :
    ltS64_boxOk 12 ⟨10481, 10993, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_133 :
    ltS64_boxOk 12 ⟨10993, 11505, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_134 :
    ltS64_boxOk 12 ⟨11505, 12017, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_135 :
    ltS64_boxOk 12 ⟨12017, 12529, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_136 :
    ltS64_boxOk 12 ⟨12529, 13041, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_137 :
    ltS64_boxOk 12 ⟨13041, 13553, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_138 :
    ltS64_boxOk 12 ⟨13553, 14065, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_139 :
    ltS64_boxOk 12 ⟨14065, 14577, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_140 :
    ltS64_boxOk 12 ⟨14577, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp12_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      12 60 1
      3713 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      12 60 1
      13 1 (ltS64_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_59 <|
  hr
private theorem ltS64_sp12_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      12 60 1
      7409 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      12 60 1
      3713 256 (ltS64_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_119 <|
  hr
private theorem ltS64_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      12 60 1
      7409 256 ltS64_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp12_140 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS64_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      12 60 1
      13 1 ltS64_sp12_boxes = true :=
  ltS64_sp12_ok_s0 <|
  ltS64_sp12_ok_s1 <|
  ltS64_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
