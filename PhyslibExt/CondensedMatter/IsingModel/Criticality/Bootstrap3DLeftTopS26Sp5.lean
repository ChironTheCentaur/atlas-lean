/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS26Core

/-!
# Single Spin Chunk 5 for `[0.505325, 0.505550] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS26` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS26_sp12_0 :
    ltS26_boxOk 12 ⟨3328, 3329, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_1 :
    ltS26_boxOk 12 ⟨3329, 3330, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_2 :
    ltS26_boxOk 12 ⟨3330, 3331, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_3 :
    ltS26_boxOk 12 ⟨3331, 3333, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_4 :
    ltS26_boxOk 12 ⟨3333, 3335, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_5 :
    ltS26_boxOk 12 ⟨3335, 3337, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_6 :
    ltS26_boxOk 12 ⟨3337, 3339, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_7 :
    ltS26_boxOk 12 ⟨3339, 3341, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_8 :
    ltS26_boxOk 12 ⟨3341, 3343, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_9 :
    ltS26_boxOk 12 ⟨3343, 3345, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_10 :
    ltS26_boxOk 12 ⟨3345, 3347, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_11 :
    ltS26_boxOk 12 ⟨3347, 3349, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_12 :
    ltS26_boxOk 12 ⟨3349, 3353, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_13 :
    ltS26_boxOk 12 ⟨3353, 3357, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_14 :
    ltS26_boxOk 12 ⟨3357, 3361, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_15 :
    ltS26_boxOk 12 ⟨3361, 3365, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_16 :
    ltS26_boxOk 12 ⟨3365, 3369, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_17 :
    ltS26_boxOk 12 ⟨3369, 3373, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_18 :
    ltS26_boxOk 12 ⟨3373, 3377, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_19 :
    ltS26_boxOk 12 ⟨3377, 3381, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_20 :
    ltS26_boxOk 12 ⟨3381, 3385, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_21 :
    ltS26_boxOk 12 ⟨3385, 3389, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_22 :
    ltS26_boxOk 12 ⟨3389, 3393, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_23 :
    ltS26_boxOk 12 ⟨3393, 3397, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_24 :
    ltS26_boxOk 12 ⟨3397, 3401, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_25 :
    ltS26_boxOk 12 ⟨3401, 3405, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_26 :
    ltS26_boxOk 12 ⟨3405, 3409, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_27 :
    ltS26_boxOk 12 ⟨3409, 3413, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_28 :
    ltS26_boxOk 12 ⟨3413, 3417, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_29 :
    ltS26_boxOk 12 ⟨3417, 3421, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_30 :
    ltS26_boxOk 12 ⟨3421, 3425, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_31 :
    ltS26_boxOk 12 ⟨3425, 3429, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_32 :
    ltS26_boxOk 12 ⟨3429, 3433, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_33 :
    ltS26_boxOk 12 ⟨3433, 3437, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_34 :
    ltS26_boxOk 12 ⟨3437, 3441, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_35 :
    ltS26_boxOk 12 ⟨3441, 3445, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_36 :
    ltS26_boxOk 12 ⟨3445, 3449, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_37 :
    ltS26_boxOk 12 ⟨3449, 3453, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_38 :
    ltS26_boxOk 12 ⟨3453, 3457, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_39 :
    ltS26_boxOk 12 ⟨3457, 3461, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_40 :
    ltS26_boxOk 12 ⟨3461, 3465, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_41 :
    ltS26_boxOk 12 ⟨3465, 3469, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_42 :
    ltS26_boxOk 12 ⟨3469, 3477, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_43 :
    ltS26_boxOk 12 ⟨3477, 3485, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_44 :
    ltS26_boxOk 12 ⟨3485, 3493, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_45 :
    ltS26_boxOk 12 ⟨3493, 3501, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_46 :
    ltS26_boxOk 12 ⟨3501, 3509, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_47 :
    ltS26_boxOk 12 ⟨3509, 3517, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_48 :
    ltS26_boxOk 12 ⟨3517, 3525, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_49 :
    ltS26_boxOk 12 ⟨3525, 3533, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_50 :
    ltS26_boxOk 12 ⟨3533, 3541, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_51 :
    ltS26_boxOk 12 ⟨3541, 3549, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_52 :
    ltS26_boxOk 12 ⟨3549, 3557, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_53 :
    ltS26_boxOk 12 ⟨3557, 3565, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_54 :
    ltS26_boxOk 12 ⟨3565, 3573, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_55 :
    ltS26_boxOk 12 ⟨3573, 3581, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_56 :
    ltS26_boxOk 12 ⟨3581, 3589, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_57 :
    ltS26_boxOk 12 ⟨3589, 3597, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_58 :
    ltS26_boxOk 12 ⟨3597, 3605, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_59 :
    ltS26_boxOk 12 ⟨3605, 3613, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_60 :
    ltS26_boxOk 12 ⟨3613, 3621, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_61 :
    ltS26_boxOk 12 ⟨3621, 3629, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_62 :
    ltS26_boxOk 12 ⟨3629, 3637, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_63 :
    ltS26_boxOk 12 ⟨3637, 3645, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_64 :
    ltS26_boxOk 12 ⟨3645, 3653, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_65 :
    ltS26_boxOk 12 ⟨3653, 3661, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_66 :
    ltS26_boxOk 12 ⟨3661, 3669, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_67 :
    ltS26_boxOk 12 ⟨3669, 3677, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_68 :
    ltS26_boxOk 12 ⟨3677, 3685, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_69 :
    ltS26_boxOk 12 ⟨3685, 3693, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_70 :
    ltS26_boxOk 12 ⟨3693, 3701, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_71 :
    ltS26_boxOk 12 ⟨3701, 3709, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_72 :
    ltS26_boxOk 12 ⟨3709, 3717, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_73 :
    ltS26_boxOk 12 ⟨3717, 3725, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_74 :
    ltS26_boxOk 12 ⟨3725, 3733, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_75 :
    ltS26_boxOk 12 ⟨3733, 3741, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_76 :
    ltS26_boxOk 12 ⟨3741, 3749, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_77 :
    ltS26_boxOk 12 ⟨3749, 3757, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_78 :
    ltS26_boxOk 12 ⟨3757, 3765, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_79 :
    ltS26_boxOk 12 ⟨3765, 3773, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_80 :
    ltS26_boxOk 12 ⟨3773, 3781, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_81 :
    ltS26_boxOk 12 ⟨3781, 3789, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_82 :
    ltS26_boxOk 12 ⟨3789, 3797, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_83 :
    ltS26_boxOk 12 ⟨3797, 3805, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_84 :
    ltS26_boxOk 12 ⟨3805, 3813, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_85 :
    ltS26_boxOk 12 ⟨3813, 3821, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_86 :
    ltS26_boxOk 12 ⟨3821, 3829, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_87 :
    ltS26_boxOk 12 ⟨3829, 3837, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_88 :
    ltS26_boxOk 12 ⟨3837, 3845, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_89 :
    ltS26_boxOk 12 ⟨3845, 3853, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_90 :
    ltS26_boxOk 12 ⟨3853, 3861, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_91 :
    ltS26_boxOk 12 ⟨3861, 3869, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_92 :
    ltS26_boxOk 12 ⟨3869, 3877, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_93 :
    ltS26_boxOk 12 ⟨3877, 3893, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_94 :
    ltS26_boxOk 12 ⟨3893, 3909, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_95 :
    ltS26_boxOk 12 ⟨3909, 3925, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_96 :
    ltS26_boxOk 12 ⟨3925, 3941, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_97 :
    ltS26_boxOk 12 ⟨3941, 3957, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_98 :
    ltS26_boxOk 12 ⟨3957, 3973, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_99 :
    ltS26_boxOk 12 ⟨3973, 3989, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_100 :
    ltS26_boxOk 12 ⟨3989, 4005, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_101 :
    ltS26_boxOk 12 ⟨4005, 4021, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_102 :
    ltS26_boxOk 12 ⟨4021, 4037, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_103 :
    ltS26_boxOk 12 ⟨4037, 4053, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_104 :
    ltS26_boxOk 12 ⟨4053, 4069, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_105 :
    ltS26_boxOk 12 ⟨4069, 4085, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_106 :
    ltS26_boxOk 12 ⟨4085, 4101, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_107 :
    ltS26_boxOk 12 ⟨4101, 4117, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_108 :
    ltS26_boxOk 12 ⟨4117, 4133, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_109 :
    ltS26_boxOk 12 ⟨4133, 4149, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_110 :
    ltS26_boxOk 12 ⟨4149, 4165, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_111 :
    ltS26_boxOk 12 ⟨4165, 4181, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_112 :
    ltS26_boxOk 12 ⟨4181, 4197, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_113 :
    ltS26_boxOk 12 ⟨4197, 4213, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_114 :
    ltS26_boxOk 12 ⟨4213, 4229, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_115 :
    ltS26_boxOk 12 ⟨4229, 4245, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_116 :
    ltS26_boxOk 12 ⟨4245, 4261, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_117 :
    ltS26_boxOk 12 ⟨4261, 4277, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_118 :
    ltS26_boxOk 12 ⟨4277, 4293, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_119 :
    ltS26_boxOk 12 ⟨4293, 4309, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_120 :
    ltS26_boxOk 12 ⟨4309, 4325, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_121 :
    ltS26_boxOk 12 ⟨4325, 4341, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_122 :
    ltS26_boxOk 12 ⟨4341, 4357, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_123 :
    ltS26_boxOk 12 ⟨4357, 4373, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_124 :
    ltS26_boxOk 12 ⟨4373, 4389, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_125 :
    ltS26_boxOk 12 ⟨4389, 4405, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_126 :
    ltS26_boxOk 12 ⟨4405, 4421, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_127 :
    ltS26_boxOk 12 ⟨4421, 4453, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_128 :
    ltS26_boxOk 12 ⟨4453, 4485, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_129 :
    ltS26_boxOk 12 ⟨4485, 4517, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_130 :
    ltS26_boxOk 12 ⟨4517, 4549, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_131 :
    ltS26_boxOk 12 ⟨4549, 4581, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_132 :
    ltS26_boxOk 12 ⟨4581, 4613, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_133 :
    ltS26_boxOk 12 ⟨4613, 4645, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_134 :
    ltS26_boxOk 12 ⟨4645, 4677, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_135 :
    ltS26_boxOk 12 ⟨4677, 4709, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_136 :
    ltS26_boxOk 12 ⟨4709, 4741, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_137 :
    ltS26_boxOk 12 ⟨4741, 4773, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_138 :
    ltS26_boxOk 12 ⟨4773, 4805, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_139 :
    ltS26_boxOk 12 ⟨4805, 4837, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_140 :
    ltS26_boxOk 12 ⟨4837, 4869, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_141 :
    ltS26_boxOk 12 ⟨4869, 4901, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_142 :
    ltS26_boxOk 12 ⟨4901, 4933, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_143 :
    ltS26_boxOk 12 ⟨4933, 4965, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_144 :
    ltS26_boxOk 12 ⟨4965, 4997, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_145 :
    ltS26_boxOk 12 ⟨4997, 5029, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_146 :
    ltS26_boxOk 12 ⟨5029, 5061, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_147 :
    ltS26_boxOk 12 ⟨5061, 5093, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_148 :
    ltS26_boxOk 12 ⟨5093, 5125, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_149 :
    ltS26_boxOk 12 ⟨5125, 5157, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_150 :
    ltS26_boxOk 12 ⟨5157, 5189, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_151 :
    ltS26_boxOk 12 ⟨5189, 5221, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_152 :
    ltS26_boxOk 12 ⟨5221, 5253, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_153 :
    ltS26_boxOk 12 ⟨5253, 5285, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_154 :
    ltS26_boxOk 12 ⟨5285, 5317, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_155 :
    ltS26_boxOk 12 ⟨5317, 5381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_156 :
    ltS26_boxOk 12 ⟨5381, 5445, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_157 :
    ltS26_boxOk 12 ⟨5445, 5509, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_158 :
    ltS26_boxOk 12 ⟨5509, 5573, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_159 :
    ltS26_boxOk 12 ⟨5573, 5637, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_160 :
    ltS26_boxOk 12 ⟨5637, 5701, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_161 :
    ltS26_boxOk 12 ⟨5701, 5765, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_162 :
    ltS26_boxOk 12 ⟨5765, 5829, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_163 :
    ltS26_boxOk 12 ⟨5829, 5893, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_164 :
    ltS26_boxOk 12 ⟨5893, 5957, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_165 :
    ltS26_boxOk 12 ⟨5957, 6021, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_166 :
    ltS26_boxOk 12 ⟨6021, 6085, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_167 :
    ltS26_boxOk 12 ⟨6085, 6149, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_168 :
    ltS26_boxOk 12 ⟨6149, 6213, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_169 :
    ltS26_boxOk 12 ⟨6213, 6277, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_170 :
    ltS26_boxOk 12 ⟨6277, 6341, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_171 :
    ltS26_boxOk 12 ⟨6341, 6405, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_172 :
    ltS26_boxOk 12 ⟨6405, 6469, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_173 :
    ltS26_boxOk 12 ⟨6469, 6533, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_174 :
    ltS26_boxOk 12 ⟨6533, 6597, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_175 :
    ltS26_boxOk 12 ⟨6597, 6661, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_176 :
    ltS26_boxOk 12 ⟨6661, 6725, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_177 :
    ltS26_boxOk 12 ⟨6725, 6789, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_178 :
    ltS26_boxOk 12 ⟨6789, 6917, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_179 :
    ltS26_boxOk 12 ⟨6917, 7045, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_180 :
    ltS26_boxOk 12 ⟨7045, 7173, 256, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_181 :
    ltS26_boxOk 12 ⟨7173, 7301, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_182 :
    ltS26_boxOk 12 ⟨7301, 7429, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_183 :
    ltS26_boxOk 12 ⟨7429, 7557, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_184 :
    ltS26_boxOk 12 ⟨7557, 7685, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_185 :
    ltS26_boxOk 12 ⟨7685, 7813, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_186 :
    ltS26_boxOk 12 ⟨7813, 7941, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_187 :
    ltS26_boxOk 12 ⟨7941, 8069, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_188 :
    ltS26_boxOk 12 ⟨8069, 8197, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_189 :
    ltS26_boxOk 12 ⟨8197, 8325, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_190 :
    ltS26_boxOk 12 ⟨8325, 8453, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_191 :
    ltS26_boxOk 12 ⟨8453, 8581, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_192 :
    ltS26_boxOk 12 ⟨8581, 8709, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_193 :
    ltS26_boxOk 12 ⟨8709, 8837, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_194 :
    ltS26_boxOk 12 ⟨8837, 8965, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_195 :
    ltS26_boxOk 12 ⟨8965, 9093, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_196 :
    ltS26_boxOk 12 ⟨9093, 9221, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_197 :
    ltS26_boxOk 12 ⟨9221, 9349, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_198 :
    ltS26_boxOk 12 ⟨9349, 9477, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_199 :
    ltS26_boxOk 12 ⟨9477, 9733, 256, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_200 :
    ltS26_boxOk 12 ⟨9733, 9989, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_201 :
    ltS26_boxOk 12 ⟨9989, 10245, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_202 :
    ltS26_boxOk 12 ⟨10245, 10501, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_203 :
    ltS26_boxOk 12 ⟨10501, 10757, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_204 :
    ltS26_boxOk 12 ⟨10757, 11013, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_205 :
    ltS26_boxOk 12 ⟨11013, 11269, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_206 :
    ltS26_boxOk 12 ⟨11269, 11525, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_207 :
    ltS26_boxOk 12 ⟨11525, 11781, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_208 :
    ltS26_boxOk 12 ⟨11781, 12037, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_209 :
    ltS26_boxOk 12 ⟨12037, 12293, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_210 :
    ltS26_boxOk 12 ⟨12293, 12549, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_211 :
    ltS26_boxOk 12 ⟨12549, 12805, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_212 :
    ltS26_boxOk 12 ⟨12805, 13061, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_213 :
    ltS26_boxOk 12 ⟨13061, 13317, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_214 :
    ltS26_boxOk 12 ⟨13317, 13573, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_215 :
    ltS26_boxOk 12 ⟨13573, 13829, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_216 :
    ltS26_boxOk 12 ⟨13829, 14085, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_217 :
    ltS26_boxOk 12 ⟨14085, 14341, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_218 :
    ltS26_boxOk 12 ⟨14341, 14597, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_219 :
    ltS26_boxOk 12 ⟨14597, 15109, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_220 :
    ltS26_boxOk 12 ⟨15109, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      12 60 1
      3613 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      12 60 1
      13 1 (ltS26_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_59 <|
  hr
private theorem ltS26_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      12 60 1
      4309 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      12 60 1
      3613 256 (ltS26_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_119 <|
  hr
private theorem ltS26_sp12_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      12 60 1
      7045 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      12 60 1
      4309 256 (ltS26_sp12_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_179 <|
  hr
private theorem ltS26_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      12 60 1
      7045 256 ltS26_sp12_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp12_220 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS26_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      12 60 1
      13 1 ltS26_sp12_boxes = true :=
  ltS26_sp12_ok_s0 <|
  ltS26_sp12_ok_s1 <|
  ltS26_sp12_ok_s2 <|
  ltS26_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
