/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Core

/-!
# Single Spin Chunk 5 for `[0.5051, 0.505325] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS25` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS25_sp12_0 :
    ltS25_boxOk 12 ⟨3328, 3329, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_1 :
    ltS25_boxOk 12 ⟨3329, 3330, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_2 :
    ltS25_boxOk 12 ⟨3330, 3331, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_3 :
    ltS25_boxOk 12 ⟨3331, 3333, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_4 :
    ltS25_boxOk 12 ⟨3333, 3335, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_5 :
    ltS25_boxOk 12 ⟨3335, 3337, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_6 :
    ltS25_boxOk 12 ⟨3337, 3339, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_7 :
    ltS25_boxOk 12 ⟨3339, 3341, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_8 :
    ltS25_boxOk 12 ⟨3341, 3343, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_9 :
    ltS25_boxOk 12 ⟨3343, 3345, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_10 :
    ltS25_boxOk 12 ⟨3345, 3347, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_11 :
    ltS25_boxOk 12 ⟨3347, 3349, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_12 :
    ltS25_boxOk 12 ⟨3349, 3353, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_13 :
    ltS25_boxOk 12 ⟨3353, 3357, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_14 :
    ltS25_boxOk 12 ⟨3357, 3361, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_15 :
    ltS25_boxOk 12 ⟨3361, 3365, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_16 :
    ltS25_boxOk 12 ⟨3365, 3369, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_17 :
    ltS25_boxOk 12 ⟨3369, 3373, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_18 :
    ltS25_boxOk 12 ⟨3373, 3377, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_19 :
    ltS25_boxOk 12 ⟨3377, 3381, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_20 :
    ltS25_boxOk 12 ⟨3381, 3385, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_21 :
    ltS25_boxOk 12 ⟨3385, 3389, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_22 :
    ltS25_boxOk 12 ⟨3389, 3393, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_23 :
    ltS25_boxOk 12 ⟨3393, 3397, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_24 :
    ltS25_boxOk 12 ⟨3397, 3401, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_25 :
    ltS25_boxOk 12 ⟨3401, 3405, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_26 :
    ltS25_boxOk 12 ⟨3405, 3409, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_27 :
    ltS25_boxOk 12 ⟨3409, 3413, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_28 :
    ltS25_boxOk 12 ⟨3413, 3417, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_29 :
    ltS25_boxOk 12 ⟨3417, 3421, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_30 :
    ltS25_boxOk 12 ⟨3421, 3425, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_31 :
    ltS25_boxOk 12 ⟨3425, 3429, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_32 :
    ltS25_boxOk 12 ⟨3429, 3433, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_33 :
    ltS25_boxOk 12 ⟨3433, 3437, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_34 :
    ltS25_boxOk 12 ⟨3437, 3441, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_35 :
    ltS25_boxOk 12 ⟨3441, 3445, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_36 :
    ltS25_boxOk 12 ⟨3445, 3449, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_37 :
    ltS25_boxOk 12 ⟨3449, 3453, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_38 :
    ltS25_boxOk 12 ⟨3453, 3457, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_39 :
    ltS25_boxOk 12 ⟨3457, 3461, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_40 :
    ltS25_boxOk 12 ⟨3461, 3465, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_41 :
    ltS25_boxOk 12 ⟨3465, 3473, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_42 :
    ltS25_boxOk 12 ⟨3473, 3481, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_43 :
    ltS25_boxOk 12 ⟨3481, 3489, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_44 :
    ltS25_boxOk 12 ⟨3489, 3497, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_45 :
    ltS25_boxOk 12 ⟨3497, 3505, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_46 :
    ltS25_boxOk 12 ⟨3505, 3513, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_47 :
    ltS25_boxOk 12 ⟨3513, 3521, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_48 :
    ltS25_boxOk 12 ⟨3521, 3529, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_49 :
    ltS25_boxOk 12 ⟨3529, 3537, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_50 :
    ltS25_boxOk 12 ⟨3537, 3545, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_51 :
    ltS25_boxOk 12 ⟨3545, 3553, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_52 :
    ltS25_boxOk 12 ⟨3553, 3561, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_53 :
    ltS25_boxOk 12 ⟨3561, 3569, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_54 :
    ltS25_boxOk 12 ⟨3569, 3577, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_55 :
    ltS25_boxOk 12 ⟨3577, 3585, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_56 :
    ltS25_boxOk 12 ⟨3585, 3593, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_57 :
    ltS25_boxOk 12 ⟨3593, 3601, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_58 :
    ltS25_boxOk 12 ⟨3601, 3609, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_59 :
    ltS25_boxOk 12 ⟨3609, 3617, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_60 :
    ltS25_boxOk 12 ⟨3617, 3625, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_61 :
    ltS25_boxOk 12 ⟨3625, 3633, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_62 :
    ltS25_boxOk 12 ⟨3633, 3641, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_63 :
    ltS25_boxOk 12 ⟨3641, 3649, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_64 :
    ltS25_boxOk 12 ⟨3649, 3657, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_65 :
    ltS25_boxOk 12 ⟨3657, 3665, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_66 :
    ltS25_boxOk 12 ⟨3665, 3673, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_67 :
    ltS25_boxOk 12 ⟨3673, 3681, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_68 :
    ltS25_boxOk 12 ⟨3681, 3689, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_69 :
    ltS25_boxOk 12 ⟨3689, 3697, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_70 :
    ltS25_boxOk 12 ⟨3697, 3705, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_71 :
    ltS25_boxOk 12 ⟨3705, 3713, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_72 :
    ltS25_boxOk 12 ⟨3713, 3721, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_73 :
    ltS25_boxOk 12 ⟨3721, 3729, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_74 :
    ltS25_boxOk 12 ⟨3729, 3737, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_75 :
    ltS25_boxOk 12 ⟨3737, 3745, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_76 :
    ltS25_boxOk 12 ⟨3745, 3753, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_77 :
    ltS25_boxOk 12 ⟨3753, 3761, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_78 :
    ltS25_boxOk 12 ⟨3761, 3769, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_79 :
    ltS25_boxOk 12 ⟨3769, 3777, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_80 :
    ltS25_boxOk 12 ⟨3777, 3785, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_81 :
    ltS25_boxOk 12 ⟨3785, 3793, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_82 :
    ltS25_boxOk 12 ⟨3793, 3801, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_83 :
    ltS25_boxOk 12 ⟨3801, 3809, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_84 :
    ltS25_boxOk 12 ⟨3809, 3817, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_85 :
    ltS25_boxOk 12 ⟨3817, 3825, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_86 :
    ltS25_boxOk 12 ⟨3825, 3833, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_87 :
    ltS25_boxOk 12 ⟨3833, 3841, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_88 :
    ltS25_boxOk 12 ⟨3841, 3849, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_89 :
    ltS25_boxOk 12 ⟨3849, 3857, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_90 :
    ltS25_boxOk 12 ⟨3857, 3865, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_91 :
    ltS25_boxOk 12 ⟨3865, 3873, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_92 :
    ltS25_boxOk 12 ⟨3873, 3889, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_93 :
    ltS25_boxOk 12 ⟨3889, 3905, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_94 :
    ltS25_boxOk 12 ⟨3905, 3921, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_95 :
    ltS25_boxOk 12 ⟨3921, 3937, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_96 :
    ltS25_boxOk 12 ⟨3937, 3953, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_97 :
    ltS25_boxOk 12 ⟨3953, 3969, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_98 :
    ltS25_boxOk 12 ⟨3969, 3985, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_99 :
    ltS25_boxOk 12 ⟨3985, 4001, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_100 :
    ltS25_boxOk 12 ⟨4001, 4017, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_101 :
    ltS25_boxOk 12 ⟨4017, 4033, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_102 :
    ltS25_boxOk 12 ⟨4033, 4049, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_103 :
    ltS25_boxOk 12 ⟨4049, 4065, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_104 :
    ltS25_boxOk 12 ⟨4065, 4081, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_105 :
    ltS25_boxOk 12 ⟨4081, 4097, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_106 :
    ltS25_boxOk 12 ⟨4097, 4113, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_107 :
    ltS25_boxOk 12 ⟨4113, 4129, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_108 :
    ltS25_boxOk 12 ⟨4129, 4145, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_109 :
    ltS25_boxOk 12 ⟨4145, 4161, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_110 :
    ltS25_boxOk 12 ⟨4161, 4177, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_111 :
    ltS25_boxOk 12 ⟨4177, 4193, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_112 :
    ltS25_boxOk 12 ⟨4193, 4209, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_113 :
    ltS25_boxOk 12 ⟨4209, 4225, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_114 :
    ltS25_boxOk 12 ⟨4225, 4241, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_115 :
    ltS25_boxOk 12 ⟨4241, 4257, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_116 :
    ltS25_boxOk 12 ⟨4257, 4273, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_117 :
    ltS25_boxOk 12 ⟨4273, 4289, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_118 :
    ltS25_boxOk 12 ⟨4289, 4305, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_119 :
    ltS25_boxOk 12 ⟨4305, 4321, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_120 :
    ltS25_boxOk 12 ⟨4321, 4337, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_121 :
    ltS25_boxOk 12 ⟨4337, 4353, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_122 :
    ltS25_boxOk 12 ⟨4353, 4369, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_123 :
    ltS25_boxOk 12 ⟨4369, 4385, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_124 :
    ltS25_boxOk 12 ⟨4385, 4401, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_125 :
    ltS25_boxOk 12 ⟨4401, 4417, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_126 :
    ltS25_boxOk 12 ⟨4417, 4449, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_127 :
    ltS25_boxOk 12 ⟨4449, 4481, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_128 :
    ltS25_boxOk 12 ⟨4481, 4513, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_129 :
    ltS25_boxOk 12 ⟨4513, 4545, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_130 :
    ltS25_boxOk 12 ⟨4545, 4577, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_131 :
    ltS25_boxOk 12 ⟨4577, 4609, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_132 :
    ltS25_boxOk 12 ⟨4609, 4641, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_133 :
    ltS25_boxOk 12 ⟨4641, 4673, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_134 :
    ltS25_boxOk 12 ⟨4673, 4705, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_135 :
    ltS25_boxOk 12 ⟨4705, 4737, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_136 :
    ltS25_boxOk 12 ⟨4737, 4769, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_137 :
    ltS25_boxOk 12 ⟨4769, 4801, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_138 :
    ltS25_boxOk 12 ⟨4801, 4833, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_139 :
    ltS25_boxOk 12 ⟨4833, 4865, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_140 :
    ltS25_boxOk 12 ⟨4865, 4897, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_141 :
    ltS25_boxOk 12 ⟨4897, 4929, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_142 :
    ltS25_boxOk 12 ⟨4929, 4961, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_143 :
    ltS25_boxOk 12 ⟨4961, 4993, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_144 :
    ltS25_boxOk 12 ⟨4993, 5025, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_145 :
    ltS25_boxOk 12 ⟨5025, 5057, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_146 :
    ltS25_boxOk 12 ⟨5057, 5089, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_147 :
    ltS25_boxOk 12 ⟨5089, 5121, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_148 :
    ltS25_boxOk 12 ⟨5121, 5153, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_149 :
    ltS25_boxOk 12 ⟨5153, 5185, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_150 :
    ltS25_boxOk 12 ⟨5185, 5217, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_151 :
    ltS25_boxOk 12 ⟨5217, 5249, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_152 :
    ltS25_boxOk 12 ⟨5249, 5281, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_153 :
    ltS25_boxOk 12 ⟨5281, 5313, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_154 :
    ltS25_boxOk 12 ⟨5313, 5377, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_155 :
    ltS25_boxOk 12 ⟨5377, 5441, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_156 :
    ltS25_boxOk 12 ⟨5441, 5505, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_157 :
    ltS25_boxOk 12 ⟨5505, 5569, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_158 :
    ltS25_boxOk 12 ⟨5569, 5633, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_159 :
    ltS25_boxOk 12 ⟨5633, 5697, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_160 :
    ltS25_boxOk 12 ⟨5697, 5761, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_161 :
    ltS25_boxOk 12 ⟨5761, 5825, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_162 :
    ltS25_boxOk 12 ⟨5825, 5889, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_163 :
    ltS25_boxOk 12 ⟨5889, 5953, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_164 :
    ltS25_boxOk 12 ⟨5953, 6017, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_165 :
    ltS25_boxOk 12 ⟨6017, 6081, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_166 :
    ltS25_boxOk 12 ⟨6081, 6145, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_167 :
    ltS25_boxOk 12 ⟨6145, 6209, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_168 :
    ltS25_boxOk 12 ⟨6209, 6273, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_169 :
    ltS25_boxOk 12 ⟨6273, 6337, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_170 :
    ltS25_boxOk 12 ⟨6337, 6401, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_171 :
    ltS25_boxOk 12 ⟨6401, 6465, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_172 :
    ltS25_boxOk 12 ⟨6465, 6529, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_173 :
    ltS25_boxOk 12 ⟨6529, 6593, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_174 :
    ltS25_boxOk 12 ⟨6593, 6657, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_175 :
    ltS25_boxOk 12 ⟨6657, 6721, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_176 :
    ltS25_boxOk 12 ⟨6721, 6785, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_177 :
    ltS25_boxOk 12 ⟨6785, 6913, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_178 :
    ltS25_boxOk 12 ⟨6913, 7041, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_179 :
    ltS25_boxOk 12 ⟨7041, 7169, 256, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_180 :
    ltS25_boxOk 12 ⟨7169, 7297, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_181 :
    ltS25_boxOk 12 ⟨7297, 7425, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_182 :
    ltS25_boxOk 12 ⟨7425, 7553, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_183 :
    ltS25_boxOk 12 ⟨7553, 7681, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_184 :
    ltS25_boxOk 12 ⟨7681, 7809, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_185 :
    ltS25_boxOk 12 ⟨7809, 7937, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_186 :
    ltS25_boxOk 12 ⟨7937, 8065, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_187 :
    ltS25_boxOk 12 ⟨8065, 8193, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_188 :
    ltS25_boxOk 12 ⟨8193, 8321, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_189 :
    ltS25_boxOk 12 ⟨8321, 8449, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_190 :
    ltS25_boxOk 12 ⟨8449, 8577, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_191 :
    ltS25_boxOk 12 ⟨8577, 8705, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_192 :
    ltS25_boxOk 12 ⟨8705, 8833, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_193 :
    ltS25_boxOk 12 ⟨8833, 8961, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_194 :
    ltS25_boxOk 12 ⟨8961, 9089, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_195 :
    ltS25_boxOk 12 ⟨9089, 9217, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_196 :
    ltS25_boxOk 12 ⟨9217, 9345, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_197 :
    ltS25_boxOk 12 ⟨9345, 9473, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_198 :
    ltS25_boxOk 12 ⟨9473, 9729, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_199 :
    ltS25_boxOk 12 ⟨9729, 9985, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_200 :
    ltS25_boxOk 12 ⟨9985, 10241, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_201 :
    ltS25_boxOk 12 ⟨10241, 10497, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_202 :
    ltS25_boxOk 12 ⟨10497, 10753, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_203 :
    ltS25_boxOk 12 ⟨10753, 11009, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_204 :
    ltS25_boxOk 12 ⟨11009, 11265, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_205 :
    ltS25_boxOk 12 ⟨11265, 11521, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_206 :
    ltS25_boxOk 12 ⟨11521, 11777, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_207 :
    ltS25_boxOk 12 ⟨11777, 12033, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_208 :
    ltS25_boxOk 12 ⟨12033, 12289, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_209 :
    ltS25_boxOk 12 ⟨12289, 12545, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_210 :
    ltS25_boxOk 12 ⟨12545, 12801, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_211 :
    ltS25_boxOk 12 ⟨12801, 13057, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_212 :
    ltS25_boxOk 12 ⟨13057, 13313, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_213 :
    ltS25_boxOk 12 ⟨13313, 13569, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_214 :
    ltS25_boxOk 12 ⟨13569, 13825, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_215 :
    ltS25_boxOk 12 ⟨13825, 14081, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_216 :
    ltS25_boxOk 12 ⟨14081, 14337, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_217 :
    ltS25_boxOk 12 ⟨14337, 14593, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_218 :
    ltS25_boxOk 12 ⟨14593, 15105, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_219 :
    ltS25_boxOk 12 ⟨15105, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      12 60 1
      3617 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      12 60 1
      13 1 (ltS25_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_59 <|
  hr
private theorem ltS25_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      12 60 1
      4321 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      12 60 1
      3617 256 (ltS25_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_119 <|
  hr
private theorem ltS25_sp12_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      12 60 1
      7169 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      12 60 1
      4321 256 (ltS25_sp12_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_179 <|
  hr
private theorem ltS25_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      12 60 1
      7169 256 ltS25_sp12_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp12_219 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS25_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      12 60 1
      13 1 ltS25_sp12_boxes = true :=
  ltS25_sp12_ok_s0 <|
  ltS25_sp12_ok_s1 <|
  ltS25_sp12_ok_s2 <|
  ltS25_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
