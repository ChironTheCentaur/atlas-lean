/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Core

/-!
# Single Spin Chunk 2 for `[0.5051, 0.505325] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS25` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS25_sp6_0 :
    ltS25_boxOk 6 ⟨3584, 3585, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_1 :
    ltS25_boxOk 6 ⟨3585, 3586, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_2 :
    ltS25_boxOk 6 ⟨3586, 3587, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_3 :
    ltS25_boxOk 6 ⟨3587, 3588, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_4 :
    ltS25_boxOk 6 ⟨3588, 3589, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_5 :
    ltS25_boxOk 6 ⟨3589, 3590, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_6 :
    ltS25_boxOk 6 ⟨3590, 3591, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_7 :
    ltS25_boxOk 6 ⟨3591, 3592, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_8 :
    ltS25_boxOk 6 ⟨3592, 3593, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_9 :
    ltS25_boxOk 6 ⟨3593, 3594, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_10 :
    ltS25_boxOk 6 ⟨3594, 3595, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_11 :
    ltS25_boxOk 6 ⟨3595, 3596, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_12 :
    ltS25_boxOk 6 ⟨3596, 3597, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_13 :
    ltS25_boxOk 6 ⟨3597, 3599, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_14 :
    ltS25_boxOk 6 ⟨3599, 3601, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_15 :
    ltS25_boxOk 6 ⟨3601, 3603, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_16 :
    ltS25_boxOk 6 ⟨3603, 3605, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_17 :
    ltS25_boxOk 6 ⟨3605, 3607, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_18 :
    ltS25_boxOk 6 ⟨3607, 3609, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_19 :
    ltS25_boxOk 6 ⟨3609, 3611, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_20 :
    ltS25_boxOk 6 ⟨3611, 3613, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_21 :
    ltS25_boxOk 6 ⟨3613, 3615, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_22 :
    ltS25_boxOk 6 ⟨3615, 3619, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_23 :
    ltS25_boxOk 6 ⟨3619, 3623, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_24 :
    ltS25_boxOk 6 ⟨3623, 3627, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_25 :
    ltS25_boxOk 6 ⟨3627, 3631, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_26 :
    ltS25_boxOk 6 ⟨3631, 3635, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_27 :
    ltS25_boxOk 6 ⟨3635, 3639, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_28 :
    ltS25_boxOk 6 ⟨3639, 3643, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_29 :
    ltS25_boxOk 6 ⟨3643, 3647, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_30 :
    ltS25_boxOk 6 ⟨3647, 3651, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_31 :
    ltS25_boxOk 6 ⟨3651, 3655, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_32 :
    ltS25_boxOk 6 ⟨3655, 3659, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_33 :
    ltS25_boxOk 6 ⟨3659, 3663, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_34 :
    ltS25_boxOk 6 ⟨3663, 3667, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_35 :
    ltS25_boxOk 6 ⟨3667, 3675, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_36 :
    ltS25_boxOk 6 ⟨3675, 3683, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_37 :
    ltS25_boxOk 6 ⟨3683, 3691, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_38 :
    ltS25_boxOk 6 ⟨3691, 3699, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_39 :
    ltS25_boxOk 6 ⟨3699, 3707, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_40 :
    ltS25_boxOk 6 ⟨3707, 3715, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_41 :
    ltS25_boxOk 6 ⟨3715, 3723, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_42 :
    ltS25_boxOk 6 ⟨3723, 3731, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_43 :
    ltS25_boxOk 6 ⟨3731, 3739, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_44 :
    ltS25_boxOk 6 ⟨3739, 3747, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_45 :
    ltS25_boxOk 6 ⟨3747, 3755, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_46 :
    ltS25_boxOk 6 ⟨3755, 3763, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_47 :
    ltS25_boxOk 6 ⟨3763, 3771, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_48 :
    ltS25_boxOk 6 ⟨3771, 3779, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_49 :
    ltS25_boxOk 6 ⟨3779, 3787, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_50 :
    ltS25_boxOk 6 ⟨3787, 3795, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_51 :
    ltS25_boxOk 6 ⟨3795, 3803, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_52 :
    ltS25_boxOk 6 ⟨3803, 3811, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_53 :
    ltS25_boxOk 6 ⟨3811, 3819, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_54 :
    ltS25_boxOk 6 ⟨3819, 3827, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_55 :
    ltS25_boxOk 6 ⟨3827, 3835, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_56 :
    ltS25_boxOk 6 ⟨3835, 3843, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_57 :
    ltS25_boxOk 6 ⟨3843, 3851, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_58 :
    ltS25_boxOk 6 ⟨3851, 3859, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_59 :
    ltS25_boxOk 6 ⟨3859, 3867, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_60 :
    ltS25_boxOk 6 ⟨3867, 3875, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_61 :
    ltS25_boxOk 6 ⟨3875, 3883, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_62 :
    ltS25_boxOk 6 ⟨3883, 3891, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_63 :
    ltS25_boxOk 6 ⟨3891, 3899, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_64 :
    ltS25_boxOk 6 ⟨3899, 3907, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_65 :
    ltS25_boxOk 6 ⟨3907, 3923, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_66 :
    ltS25_boxOk 6 ⟨3923, 3939, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_67 :
    ltS25_boxOk 6 ⟨3939, 3955, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_68 :
    ltS25_boxOk 6 ⟨3955, 3971, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_69 :
    ltS25_boxOk 6 ⟨3971, 3987, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_70 :
    ltS25_boxOk 6 ⟨3987, 4003, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_71 :
    ltS25_boxOk 6 ⟨4003, 4019, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_72 :
    ltS25_boxOk 6 ⟨4019, 4035, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_73 :
    ltS25_boxOk 6 ⟨4035, 4051, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_74 :
    ltS25_boxOk 6 ⟨4051, 4067, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_75 :
    ltS25_boxOk 6 ⟨4067, 4083, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_76 :
    ltS25_boxOk 6 ⟨4083, 4099, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_77 :
    ltS25_boxOk 6 ⟨4099, 4115, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_78 :
    ltS25_boxOk 6 ⟨4115, 4131, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_79 :
    ltS25_boxOk 6 ⟨4131, 4147, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_80 :
    ltS25_boxOk 6 ⟨4147, 4163, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_81 :
    ltS25_boxOk 6 ⟨4163, 4179, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_82 :
    ltS25_boxOk 6 ⟨4179, 4195, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_83 :
    ltS25_boxOk 6 ⟨4195, 4211, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_84 :
    ltS25_boxOk 6 ⟨4211, 4227, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_85 :
    ltS25_boxOk 6 ⟨4227, 4243, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_86 :
    ltS25_boxOk 6 ⟨4243, 4259, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_87 :
    ltS25_boxOk 6 ⟨4259, 4275, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_88 :
    ltS25_boxOk 6 ⟨4275, 4291, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_89 :
    ltS25_boxOk 6 ⟨4291, 4307, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_90 :
    ltS25_boxOk 6 ⟨4307, 4323, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_91 :
    ltS25_boxOk 6 ⟨4323, 4339, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_92 :
    ltS25_boxOk 6 ⟨4339, 4355, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_93 :
    ltS25_boxOk 6 ⟨4355, 4371, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_94 :
    ltS25_boxOk 6 ⟨4371, 4387, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_95 :
    ltS25_boxOk 6 ⟨4387, 4403, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_96 :
    ltS25_boxOk 6 ⟨4403, 4419, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_97 :
    ltS25_boxOk 6 ⟨4419, 4435, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_98 :
    ltS25_boxOk 6 ⟨4435, 4451, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_99 :
    ltS25_boxOk 6 ⟨4451, 4459, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_100 :
    ltS25_boxOk 6 ⟨4459, 4467, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_101 :
    ltS25_boxOk 6 ⟨4467, 4475, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_102 :
    ltS25_boxOk 6 ⟨4475, 4483, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_103 :
    ltS25_boxOk 6 ⟨4483, 4491, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_104 :
    ltS25_boxOk 6 ⟨4491, 4499, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_105 :
    ltS25_boxOk 6 ⟨4499, 4507, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_106 :
    ltS25_boxOk 6 ⟨4507, 4515, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_107 :
    ltS25_boxOk 6 ⟨4515, 4523, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_108 :
    ltS25_boxOk 6 ⟨4523, 4531, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_109 :
    ltS25_boxOk 6 ⟨4531, 4539, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_110 :
    ltS25_boxOk 6 ⟨4539, 4547, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_111 :
    ltS25_boxOk 6 ⟨4547, 4555, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_112 :
    ltS25_boxOk 6 ⟨4555, 4563, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_113 :
    ltS25_boxOk 6 ⟨4563, 4571, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_114 :
    ltS25_boxOk 6 ⟨4571, 4579, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_115 :
    ltS25_boxOk 6 ⟨4579, 4587, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_116 :
    ltS25_boxOk 6 ⟨4587, 4595, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_117 :
    ltS25_boxOk 6 ⟨4595, 4603, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_118 :
    ltS25_boxOk 6 ⟨4603, 4611, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_119 :
    ltS25_boxOk 6 ⟨4611, 4619, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_120 :
    ltS25_boxOk 6 ⟨4619, 4627, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_121 :
    ltS25_boxOk 6 ⟨4627, 4635, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_122 :
    ltS25_boxOk 6 ⟨4635, 4643, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_123 :
    ltS25_boxOk 6 ⟨4643, 4651, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_124 :
    ltS25_boxOk 6 ⟨4651, 4659, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_125 :
    ltS25_boxOk 6 ⟨4659, 4667, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_126 :
    ltS25_boxOk 6 ⟨4667, 4675, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_127 :
    ltS25_boxOk 6 ⟨4675, 4683, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_128 :
    ltS25_boxOk 6 ⟨4683, 4691, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_129 :
    ltS25_boxOk 6 ⟨4691, 4699, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_130 :
    ltS25_boxOk 6 ⟨4699, 4707, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_131 :
    ltS25_boxOk 6 ⟨4707, 4715, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_132 :
    ltS25_boxOk 6 ⟨4715, 4723, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_133 :
    ltS25_boxOk 6 ⟨4723, 4731, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_134 :
    ltS25_boxOk 6 ⟨4731, 4739, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_135 :
    ltS25_boxOk 6 ⟨4739, 4747, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_136 :
    ltS25_boxOk 6 ⟨4747, 4755, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_137 :
    ltS25_boxOk 6 ⟨4755, 4763, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_138 :
    ltS25_boxOk 6 ⟨4763, 4771, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_139 :
    ltS25_boxOk 6 ⟨4771, 4779, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_140 :
    ltS25_boxOk 6 ⟨4779, 4787, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_141 :
    ltS25_boxOk 6 ⟨4787, 4795, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_142 :
    ltS25_boxOk 6 ⟨4795, 4803, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_143 :
    ltS25_boxOk 6 ⟨4803, 4811, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_144 :
    ltS25_boxOk 6 ⟨4811, 4819, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_145 :
    ltS25_boxOk 6 ⟨4819, 4827, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_146 :
    ltS25_boxOk 6 ⟨4827, 4835, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_147 :
    ltS25_boxOk 6 ⟨4835, 4839, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_148 :
    ltS25_boxOk 6 ⟨4839, 4843, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_149 :
    ltS25_boxOk 6 ⟨4843, 4847, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_150 :
    ltS25_boxOk 6 ⟨4847, 4851, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_151 :
    ltS25_boxOk 6 ⟨4851, 4855, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_152 :
    ltS25_boxOk 6 ⟨4855, 4859, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_153 :
    ltS25_boxOk 6 ⟨4859, 4863, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_154 :
    ltS25_boxOk 6 ⟨4863, 4867, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_155 :
    ltS25_boxOk 6 ⟨4867, 4871, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_156 :
    ltS25_boxOk 6 ⟨4871, 4875, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_157 :
    ltS25_boxOk 6 ⟨4875, 4879, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_158 :
    ltS25_boxOk 6 ⟨4879, 4883, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_159 :
    ltS25_boxOk 6 ⟨4883, 4887, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_160 :
    ltS25_boxOk 6 ⟨4887, 4891, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_161 :
    ltS25_boxOk 6 ⟨4891, 4895, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_162 :
    ltS25_boxOk 6 ⟨4895, 4899, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_163 :
    ltS25_boxOk 6 ⟨4899, 4903, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_164 :
    ltS25_boxOk 6 ⟨4903, 4907, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_165 :
    ltS25_boxOk 6 ⟨4907, 4911, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_166 :
    ltS25_boxOk 6 ⟨4911, 4915, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_167 :
    ltS25_boxOk 6 ⟨4915, 4919, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_168 :
    ltS25_boxOk 6 ⟨4919, 4923, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_169 :
    ltS25_boxOk 6 ⟨4923, 4927, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_170 :
    ltS25_boxOk 6 ⟨4927, 4931, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_171 :
    ltS25_boxOk 6 ⟨4931, 4935, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_172 :
    ltS25_boxOk 6 ⟨4935, 4939, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_173 :
    ltS25_boxOk 6 ⟨4939, 4943, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_174 :
    ltS25_boxOk 6 ⟨4943, 4947, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_175 :
    ltS25_boxOk 6 ⟨4947, 4951, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_176 :
    ltS25_boxOk 6 ⟨4951, 4955, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_177 :
    ltS25_boxOk 6 ⟨4955, 4959, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_178 :
    ltS25_boxOk 6 ⟨4959, 4963, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_179 :
    ltS25_boxOk 6 ⟨4963, 4965, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_180 :
    ltS25_boxOk 6 ⟨4965, 4967, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_181 :
    ltS25_boxOk 6 ⟨4967, 4969, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_182 :
    ltS25_boxOk 6 ⟨4969, 4971, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_183 :
    ltS25_boxOk 6 ⟨4971, 4973, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_184 :
    ltS25_boxOk 6 ⟨4973, 4975, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_185 :
    ltS25_boxOk 6 ⟨4975, 4977, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_186 :
    ltS25_boxOk 6 ⟨4977, 4979, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_187 :
    ltS25_boxOk 6 ⟨4979, 4981, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_188 :
    ltS25_boxOk 6 ⟨4981, 4983, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_189 :
    ltS25_boxOk 6 ⟨4983, 4985, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_190 :
    ltS25_boxOk 6 ⟨4985, 4987, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_191 :
    ltS25_boxOk 6 ⟨4987, 4989, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_192 :
    ltS25_boxOk 6 ⟨4989, 4991, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_193 :
    ltS25_boxOk 6 ⟨4991, 4993, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_194 :
    ltS25_boxOk 6 ⟨4993, 4995, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_195 :
    ltS25_boxOk 6 ⟨4995, 4997, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_196 :
    ltS25_boxOk 6 ⟨4997, 4999, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_197 :
    ltS25_boxOk 6 ⟨4999, 5001, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_198 :
    ltS25_boxOk 6 ⟨5001, 5003, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_199 :
    ltS25_boxOk 6 ⟨5003, 5005, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_200 :
    ltS25_boxOk 6 ⟨5005, 5007, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_201 :
    ltS25_boxOk 6 ⟨5007, 5009, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_202 :
    ltS25_boxOk 6 ⟨5009, 5011, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_203 :
    ltS25_boxOk 6 ⟨5011, 5013, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_204 :
    ltS25_boxOk 6 ⟨5013, 5015, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_205 :
    ltS25_boxOk 6 ⟨5015, 5017, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_206 :
    ltS25_boxOk 6 ⟨5017, 5019, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_207 :
    ltS25_boxOk 6 ⟨5019, 5021, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_208 :
    ltS25_boxOk 6 ⟨5021, 5023, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_209 :
    ltS25_boxOk 6 ⟨5023, 5025, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_210 :
    ltS25_boxOk 6 ⟨5025, 5027, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_211 :
    ltS25_boxOk 6 ⟨5027, 5029, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_212 :
    ltS25_boxOk 6 ⟨5029, 5031, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_213 :
    ltS25_boxOk 6 ⟨5031, 5033, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_214 :
    ltS25_boxOk 6 ⟨5033, 5035, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_215 :
    ltS25_boxOk 6 ⟨5035, 5037, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_216 :
    ltS25_boxOk 6 ⟨5037, 5039, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_217 :
    ltS25_boxOk 6 ⟨5039, 5041, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_218 :
    ltS25_boxOk 6 ⟨5041, 5043, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_219 :
    ltS25_boxOk 6 ⟨5043, 5045, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_220 :
    ltS25_boxOk 6 ⟨5045, 5047, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_221 :
    ltS25_boxOk 6 ⟨5047, 5049, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_222 :
    ltS25_boxOk 6 ⟨5049, 5053, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_223 :
    ltS25_boxOk 6 ⟨5053, 5057, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_224 :
    ltS25_boxOk 6 ⟨5057, 5061, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_225 :
    ltS25_boxOk 6 ⟨5061, 5065, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_226 :
    ltS25_boxOk 6 ⟨5065, 5069, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_227 :
    ltS25_boxOk 6 ⟨5069, 5073, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_228 :
    ltS25_boxOk 6 ⟨5073, 5077, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_229 :
    ltS25_boxOk 6 ⟨5077, 5081, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_230 :
    ltS25_boxOk 6 ⟨5081, 5085, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_231 :
    ltS25_boxOk 6 ⟨5085, 5089, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_232 :
    ltS25_boxOk 6 ⟨5089, 5093, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_233 :
    ltS25_boxOk 6 ⟨5093, 5097, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_234 :
    ltS25_boxOk 6 ⟨5097, 5101, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_235 :
    ltS25_boxOk 6 ⟨5101, 5105, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_236 :
    ltS25_boxOk 6 ⟨5105, 5109, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_237 :
    ltS25_boxOk 6 ⟨5109, 5113, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_238 :
    ltS25_boxOk 6 ⟨5113, 5117, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_239 :
    ltS25_boxOk 6 ⟨5117, 5121, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_240 :
    ltS25_boxOk 6 ⟨5121, 5125, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_241 :
    ltS25_boxOk 6 ⟨5125, 5129, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_242 :
    ltS25_boxOk 6 ⟨5129, 5133, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_243 :
    ltS25_boxOk 6 ⟨5133, 5137, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_244 :
    ltS25_boxOk 6 ⟨5137, 5141, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_245 :
    ltS25_boxOk 6 ⟨5141, 5145, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_246 :
    ltS25_boxOk 6 ⟨5145, 5149, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_247 :
    ltS25_boxOk 6 ⟨5149, 5153, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_248 :
    ltS25_boxOk 6 ⟨5153, 5157, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_249 :
    ltS25_boxOk 6 ⟨5157, 5161, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_250 :
    ltS25_boxOk 6 ⟨5161, 5169, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_251 :
    ltS25_boxOk 6 ⟨5169, 5177, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_252 :
    ltS25_boxOk 6 ⟨5177, 5185, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_253 :
    ltS25_boxOk 6 ⟨5185, 5193, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_254 :
    ltS25_boxOk 6 ⟨5193, 5201, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_255 :
    ltS25_boxOk 6 ⟨5201, 5209, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_256 :
    ltS25_boxOk 6 ⟨5209, 5217, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_257 :
    ltS25_boxOk 6 ⟨5217, 5225, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_258 :
    ltS25_boxOk 6 ⟨5225, 5233, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_259 :
    ltS25_boxOk 6 ⟨5233, 5241, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_260 :
    ltS25_boxOk 6 ⟨5241, 5249, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_261 :
    ltS25_boxOk 6 ⟨5249, 5257, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_262 :
    ltS25_boxOk 6 ⟨5257, 5265, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_263 :
    ltS25_boxOk 6 ⟨5265, 5273, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_264 :
    ltS25_boxOk 6 ⟨5273, 5281, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_265 :
    ltS25_boxOk 6 ⟨5281, 5289, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_266 :
    ltS25_boxOk 6 ⟨5289, 5297, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_267 :
    ltS25_boxOk 6 ⟨5297, 5305, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_268 :
    ltS25_boxOk 6 ⟨5305, 5313, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_269 :
    ltS25_boxOk 6 ⟨5313, 5321, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_270 :
    ltS25_boxOk 6 ⟨5321, 5329, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_271 :
    ltS25_boxOk 6 ⟨5329, 5337, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_272 :
    ltS25_boxOk 6 ⟨5337, 5345, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_273 :
    ltS25_boxOk 6 ⟨5345, 5353, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_274 :
    ltS25_boxOk 6 ⟨5353, 5361, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_275 :
    ltS25_boxOk 6 ⟨5361, 5369, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_276 :
    ltS25_boxOk 6 ⟨5369, 5377, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_277 :
    ltS25_boxOk 6 ⟨5377, 5385, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_278 :
    ltS25_boxOk 6 ⟨5385, 5393, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_279 :
    ltS25_boxOk 6 ⟨5393, 5401, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_280 :
    ltS25_boxOk 6 ⟨5401, 5409, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_281 :
    ltS25_boxOk 6 ⟨5409, 5417, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_282 :
    ltS25_boxOk 6 ⟨5417, 5425, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_283 :
    ltS25_boxOk 6 ⟨5425, 5433, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_284 :
    ltS25_boxOk 6 ⟨5433, 5449, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_285 :
    ltS25_boxOk 6 ⟨5449, 5465, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_286 :
    ltS25_boxOk 6 ⟨5465, 5481, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_287 :
    ltS25_boxOk 6 ⟨5481, 5497, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_288 :
    ltS25_boxOk 6 ⟨5497, 5513, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_289 :
    ltS25_boxOk 6 ⟨5513, 5529, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_290 :
    ltS25_boxOk 6 ⟨5529, 5545, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_291 :
    ltS25_boxOk 6 ⟨5545, 5561, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_292 :
    ltS25_boxOk 6 ⟨5561, 5577, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_293 :
    ltS25_boxOk 6 ⟨5577, 5593, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_294 :
    ltS25_boxOk 6 ⟨5593, 5609, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_295 :
    ltS25_boxOk 6 ⟨5609, 5625, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_296 :
    ltS25_boxOk 6 ⟨5625, 5641, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_297 :
    ltS25_boxOk 6 ⟨5641, 5657, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_298 :
    ltS25_boxOk 6 ⟨5657, 5673, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_299 :
    ltS25_boxOk 6 ⟨5673, 5689, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_300 :
    ltS25_boxOk 6 ⟨5689, 5705, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_301 :
    ltS25_boxOk 6 ⟨5705, 5721, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_302 :
    ltS25_boxOk 6 ⟨5721, 5737, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_303 :
    ltS25_boxOk 6 ⟨5737, 5753, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_304 :
    ltS25_boxOk 6 ⟨5753, 5769, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_305 :
    ltS25_boxOk 6 ⟨5769, 5785, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_306 :
    ltS25_boxOk 6 ⟨5785, 5801, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_307 :
    ltS25_boxOk 6 ⟨5801, 5817, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_308 :
    ltS25_boxOk 6 ⟨5817, 5833, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_309 :
    ltS25_boxOk 6 ⟨5833, 5849, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_310 :
    ltS25_boxOk 6 ⟨5849, 5865, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_311 :
    ltS25_boxOk 6 ⟨5865, 5881, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_312 :
    ltS25_boxOk 6 ⟨5881, 5897, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_313 :
    ltS25_boxOk 6 ⟨5897, 5913, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_314 :
    ltS25_boxOk 6 ⟨5913, 5929, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_315 :
    ltS25_boxOk 6 ⟨5929, 5945, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_316 :
    ltS25_boxOk 6 ⟨5945, 5961, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_317 :
    ltS25_boxOk 6 ⟨5961, 5977, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_318 :
    ltS25_boxOk 6 ⟨5977, 5993, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_319 :
    ltS25_boxOk 6 ⟨5993, 6009, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_320 :
    ltS25_boxOk 6 ⟨6009, 6025, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_321 :
    ltS25_boxOk 6 ⟨6025, 6041, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_322 :
    ltS25_boxOk 6 ⟨6041, 6057, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_323 :
    ltS25_boxOk 6 ⟨6057, 6089, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_324 :
    ltS25_boxOk 6 ⟨6089, 6121, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_325 :
    ltS25_boxOk 6 ⟨6121, 6153, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_326 :
    ltS25_boxOk 6 ⟨6153, 6185, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_327 :
    ltS25_boxOk 6 ⟨6185, 6217, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_328 :
    ltS25_boxOk 6 ⟨6217, 6249, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_329 :
    ltS25_boxOk 6 ⟨6249, 6281, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_330 :
    ltS25_boxOk 6 ⟨6281, 6313, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_331 :
    ltS25_boxOk 6 ⟨6313, 6345, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_332 :
    ltS25_boxOk 6 ⟨6345, 6377, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_333 :
    ltS25_boxOk 6 ⟨6377, 6409, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_334 :
    ltS25_boxOk 6 ⟨6409, 6441, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_335 :
    ltS25_boxOk 6 ⟨6441, 6473, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_336 :
    ltS25_boxOk 6 ⟨6473, 6505, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_337 :
    ltS25_boxOk 6 ⟨6505, 6537, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_338 :
    ltS25_boxOk 6 ⟨6537, 6569, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_339 :
    ltS25_boxOk 6 ⟨6569, 6601, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_340 :
    ltS25_boxOk 6 ⟨6601, 6633, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_341 :
    ltS25_boxOk 6 ⟨6633, 6665, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_342 :
    ltS25_boxOk 6 ⟨6665, 6697, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_343 :
    ltS25_boxOk 6 ⟨6697, 6729, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_344 :
    ltS25_boxOk 6 ⟨6729, 6761, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_345 :
    ltS25_boxOk 6 ⟨6761, 6793, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_346 :
    ltS25_boxOk 6 ⟨6793, 6825, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_347 :
    ltS25_boxOk 6 ⟨6825, 6857, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_348 :
    ltS25_boxOk 6 ⟨6857, 6889, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_349 :
    ltS25_boxOk 6 ⟨6889, 6921, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_350 :
    ltS25_boxOk 6 ⟨6921, 6953, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_351 :
    ltS25_boxOk 6 ⟨6953, 6985, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_352 :
    ltS25_boxOk 6 ⟨6985, 7017, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_353 :
    ltS25_boxOk 6 ⟨7017, 7049, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_354 :
    ltS25_boxOk 6 ⟨7049, 7081, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_355 :
    ltS25_boxOk 6 ⟨7081, 7113, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_356 :
    ltS25_boxOk 6 ⟨7113, 7145, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_357 :
    ltS25_boxOk 6 ⟨7145, 7209, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_358 :
    ltS25_boxOk 6 ⟨7209, 7273, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_359 :
    ltS25_boxOk 6 ⟨7273, 7337, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_360 :
    ltS25_boxOk 6 ⟨7337, 7401, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_361 :
    ltS25_boxOk 6 ⟨7401, 7465, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_362 :
    ltS25_boxOk 6 ⟨7465, 7529, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_363 :
    ltS25_boxOk 6 ⟨7529, 7593, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_364 :
    ltS25_boxOk 6 ⟨7593, 7657, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_365 :
    ltS25_boxOk 6 ⟨7657, 7721, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_366 :
    ltS25_boxOk 6 ⟨7721, 7785, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_367 :
    ltS25_boxOk 6 ⟨7785, 7849, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_368 :
    ltS25_boxOk 6 ⟨7849, 7913, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_369 :
    ltS25_boxOk 6 ⟨7913, 7977, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_370 :
    ltS25_boxOk 6 ⟨7977, 8041, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_371 :
    ltS25_boxOk 6 ⟨8041, 8105, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_372 :
    ltS25_boxOk 6 ⟨8105, 8169, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_373 :
    ltS25_boxOk 6 ⟨8169, 8233, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_374 :
    ltS25_boxOk 6 ⟨8233, 8297, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_375 :
    ltS25_boxOk 6 ⟨8297, 8361, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_376 :
    ltS25_boxOk 6 ⟨8361, 8425, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_377 :
    ltS25_boxOk 6 ⟨8425, 8489, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_378 :
    ltS25_boxOk 6 ⟨8489, 8553, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_379 :
    ltS25_boxOk 6 ⟨8553, 8617, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_380 :
    ltS25_boxOk 6 ⟨8617, 8681, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_381 :
    ltS25_boxOk 6 ⟨8681, 8745, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_382 :
    ltS25_boxOk 6 ⟨8745, 8809, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_383 :
    ltS25_boxOk 6 ⟨8809, 8873, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_384 :
    ltS25_boxOk 6 ⟨8873, 9001, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_385 :
    ltS25_boxOk 6 ⟨9001, 9129, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_386 :
    ltS25_boxOk 6 ⟨9129, 9257, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_387 :
    ltS25_boxOk 6 ⟨9257, 9385, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_388 :
    ltS25_boxOk 6 ⟨9385, 9513, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_389 :
    ltS25_boxOk 6 ⟨9513, 9641, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_390 :
    ltS25_boxOk 6 ⟨9641, 9769, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_391 :
    ltS25_boxOk 6 ⟨9769, 9897, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_392 :
    ltS25_boxOk 6 ⟨9897, 10025, 512, 21, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_393 :
    ltS25_boxOk 6 ⟨10025, 10153, 512, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_394 :
    ltS25_boxOk 6 ⟨10153, 10281, 512, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_395 :
    ltS25_boxOk 6 ⟨10281, 10409, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_396 :
    ltS25_boxOk 6 ⟨10409, 10537, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_397 :
    ltS25_boxOk 6 ⟨10537, 10665, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_398 :
    ltS25_boxOk 6 ⟨10665, 10793, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_399 :
    ltS25_boxOk 6 ⟨10793, 10921, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_400 :
    ltS25_boxOk 6 ⟨10921, 11049, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_401 :
    ltS25_boxOk 6 ⟨11049, 11177, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_402 :
    ltS25_boxOk 6 ⟨11177, 11305, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_403 :
    ltS25_boxOk 6 ⟨11305, 11433, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_404 :
    ltS25_boxOk 6 ⟨11433, 11561, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_405 :
    ltS25_boxOk 6 ⟨11561, 11689, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_406 :
    ltS25_boxOk 6 ⟨11689, 11817, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_407 :
    ltS25_boxOk 6 ⟨11817, 12073, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_408 :
    ltS25_boxOk 6 ⟨12073, 12329, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_409 :
    ltS25_boxOk 6 ⟨12329, 12585, 512, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_410 :
    ltS25_boxOk 6 ⟨12585, 12841, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_411 :
    ltS25_boxOk 6 ⟨12841, 13097, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_412 :
    ltS25_boxOk 6 ⟨13097, 13353, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_413 :
    ltS25_boxOk 6 ⟨13353, 13609, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_414 :
    ltS25_boxOk 6 ⟨13609, 13865, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_415 :
    ltS25_boxOk 6 ⟨13865, 14121, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_416 :
    ltS25_boxOk 6 ⟨14121, 14377, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_417 :
    ltS25_boxOk 6 ⟨14377, 14633, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_418 :
    ltS25_boxOk 6 ⟨14633, 14889, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_419 :
    ltS25_boxOk 6 ⟨14889, 15145, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_420 :
    ltS25_boxOk 6 ⟨15145, 15401, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_421 :
    ltS25_boxOk 6 ⟨15401, 15657, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_422 :
    ltS25_boxOk 6 ⟨15657, 15913, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_423 :
    ltS25_boxOk 6 ⟨15913, 16169, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_424 :
    ltS25_boxOk 6 ⟨16169, 16425, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_425 :
    ltS25_boxOk 6 ⟨16425, 16681, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_426 :
    ltS25_boxOk 6 ⟨16681, 16937, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_427 :
    ltS25_boxOk 6 ⟨16937, 17193, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_428 :
    ltS25_boxOk 6 ⟨17193, 17705, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_429 :
    ltS25_boxOk 6 ⟨17705, 18217, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_430 :
    ltS25_boxOk 6 ⟨18217, 18729, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_431 :
    ltS25_boxOk 6 ⟨18729, 19241, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_432 :
    ltS25_boxOk 6 ⟨19241, 19753, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_433 :
    ltS25_boxOk 6 ⟨19753, 20265, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_434 :
    ltS25_boxOk 6 ⟨20265, 20777, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_435 :
    ltS25_boxOk 6 ⟨20777, 21289, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_436 :
    ltS25_boxOk 6 ⟨21289, 21801, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_437 :
    ltS25_boxOk 6 ⟨21801, 22313, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_438 :
    ltS25_boxOk 6 ⟨22313, 22825, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_439 :
    ltS25_boxOk 6 ⟨22825, 23337, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_440 :
    ltS25_boxOk 6 ⟨23337, 23849, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_441 :
    ltS25_boxOk 6 ⟨23849, 24361, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_442 :
    ltS25_boxOk 6 ⟨24361, 24873, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_443 :
    ltS25_boxOk 6 ⟨24873, 25385, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_444 :
    ltS25_boxOk 6 ⟨25385, 25897, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_445 :
    ltS25_boxOk 6 ⟨25897, 26409, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_446 :
    ltS25_boxOk 6 ⟨26409, 26921, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_447 :
    ltS25_boxOk 6 ⟨26921, 27433, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_448 :
    ltS25_boxOk 6 ⟨27433, 27945, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_449 :
    ltS25_boxOk 6 ⟨27945, 28969, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_450 :
    ltS25_boxOk 6 ⟨57938, 59689, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_451 :
    ltS25_boxOk 6 ⟨59689, 61440, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      3867 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      7 1 (ltS25_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_59 <|
  hr
private theorem ltS25_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      4619 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      3867 512 (ltS25_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_119 <|
  hr
private theorem ltS25_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      4965 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      4619 512 (ltS25_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_179 <|
  hr
private theorem ltS25_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      5121 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      4965 512 (ltS25_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_239 <|
  hr
private theorem ltS25_sp6_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      5689 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      5121 512 (ltS25_sp6_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_299 <|
  hr
private theorem ltS25_sp6_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      7337 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      5689 512 (ltS25_sp6_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_359 <|
  hr
private theorem ltS25_sp6_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      15145 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      7337 512 (ltS25_sp6_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_419 <|
  hr
private theorem ltS25_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      15145 512 ltS25_sp6_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp6_451 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS25_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      6 60 1
      7 1 ltS25_sp6_boxes = true :=
  ltS25_sp6_ok_s0 <|
  ltS25_sp6_ok_s1 <|
  ltS25_sp6_ok_s2 <|
  ltS25_sp6_ok_s3 <|
  ltS25_sp6_ok_s4 <|
  ltS25_sp6_ok_s5 <|
  ltS25_sp6_ok_s6 <|
  ltS25_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
