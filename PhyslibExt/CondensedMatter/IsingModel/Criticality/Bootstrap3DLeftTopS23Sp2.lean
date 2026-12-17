/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS23Core

/-!
# Single Spin Chunk 2 for `[0.5044, 0.5048] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS23` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS23_sp6_0 :
    ltS23_boxOk 6 ⟨3584, 3585, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_1 :
    ltS23_boxOk 6 ⟨3585, 3586, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_2 :
    ltS23_boxOk 6 ⟨3586, 3587, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_3 :
    ltS23_boxOk 6 ⟨3587, 3588, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_4 :
    ltS23_boxOk 6 ⟨3588, 3589, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_5 :
    ltS23_boxOk 6 ⟨3589, 3590, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_6 :
    ltS23_boxOk 6 ⟨3590, 3591, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_7 :
    ltS23_boxOk 6 ⟨3591, 3592, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_8 :
    ltS23_boxOk 6 ⟨3592, 3593, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_9 :
    ltS23_boxOk 6 ⟨3593, 3594, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_10 :
    ltS23_boxOk 6 ⟨3594, 3595, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_11 :
    ltS23_boxOk 6 ⟨3595, 3597, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_12 :
    ltS23_boxOk 6 ⟨3597, 3599, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_13 :
    ltS23_boxOk 6 ⟨3599, 3601, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_14 :
    ltS23_boxOk 6 ⟨3601, 3603, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_15 :
    ltS23_boxOk 6 ⟨3603, 3605, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_16 :
    ltS23_boxOk 6 ⟨3605, 3607, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_17 :
    ltS23_boxOk 6 ⟨3607, 3609, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_18 :
    ltS23_boxOk 6 ⟨3609, 3611, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_19 :
    ltS23_boxOk 6 ⟨3611, 3613, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_20 :
    ltS23_boxOk 6 ⟨3613, 3615, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_21 :
    ltS23_boxOk 6 ⟨3615, 3619, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_22 :
    ltS23_boxOk 6 ⟨3619, 3623, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_23 :
    ltS23_boxOk 6 ⟨3623, 3627, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_24 :
    ltS23_boxOk 6 ⟨3627, 3631, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_25 :
    ltS23_boxOk 6 ⟨3631, 3635, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_26 :
    ltS23_boxOk 6 ⟨3635, 3639, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_27 :
    ltS23_boxOk 6 ⟨3639, 3643, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_28 :
    ltS23_boxOk 6 ⟨3643, 3647, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_29 :
    ltS23_boxOk 6 ⟨3647, 3651, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_30 :
    ltS23_boxOk 6 ⟨3651, 3655, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_31 :
    ltS23_boxOk 6 ⟨3655, 3659, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_32 :
    ltS23_boxOk 6 ⟨3659, 3663, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_33 :
    ltS23_boxOk 6 ⟨3663, 3667, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_34 :
    ltS23_boxOk 6 ⟨3667, 3675, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_35 :
    ltS23_boxOk 6 ⟨3675, 3683, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_36 :
    ltS23_boxOk 6 ⟨3683, 3691, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_37 :
    ltS23_boxOk 6 ⟨3691, 3699, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_38 :
    ltS23_boxOk 6 ⟨3699, 3707, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_39 :
    ltS23_boxOk 6 ⟨3707, 3715, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_40 :
    ltS23_boxOk 6 ⟨3715, 3723, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_41 :
    ltS23_boxOk 6 ⟨3723, 3731, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_42 :
    ltS23_boxOk 6 ⟨3731, 3739, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_43 :
    ltS23_boxOk 6 ⟨3739, 3747, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_44 :
    ltS23_boxOk 6 ⟨3747, 3755, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_45 :
    ltS23_boxOk 6 ⟨3755, 3763, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_46 :
    ltS23_boxOk 6 ⟨3763, 3771, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_47 :
    ltS23_boxOk 6 ⟨3771, 3779, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_48 :
    ltS23_boxOk 6 ⟨3779, 3787, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_49 :
    ltS23_boxOk 6 ⟨3787, 3795, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_50 :
    ltS23_boxOk 6 ⟨3795, 3803, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_51 :
    ltS23_boxOk 6 ⟨3803, 3811, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_52 :
    ltS23_boxOk 6 ⟨3811, 3819, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_53 :
    ltS23_boxOk 6 ⟨3819, 3827, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_54 :
    ltS23_boxOk 6 ⟨3827, 3835, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_55 :
    ltS23_boxOk 6 ⟨3835, 3843, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_56 :
    ltS23_boxOk 6 ⟨3843, 3851, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_57 :
    ltS23_boxOk 6 ⟨3851, 3859, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_58 :
    ltS23_boxOk 6 ⟨3859, 3867, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_59 :
    ltS23_boxOk 6 ⟨3867, 3875, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_60 :
    ltS23_boxOk 6 ⟨3875, 3883, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_61 :
    ltS23_boxOk 6 ⟨3883, 3891, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_62 :
    ltS23_boxOk 6 ⟨3891, 3899, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_63 :
    ltS23_boxOk 6 ⟨3899, 3907, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_64 :
    ltS23_boxOk 6 ⟨3907, 3923, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_65 :
    ltS23_boxOk 6 ⟨3923, 3939, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_66 :
    ltS23_boxOk 6 ⟨3939, 3955, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_67 :
    ltS23_boxOk 6 ⟨3955, 3971, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_68 :
    ltS23_boxOk 6 ⟨3971, 3987, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_69 :
    ltS23_boxOk 6 ⟨3987, 4003, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_70 :
    ltS23_boxOk 6 ⟨4003, 4019, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_71 :
    ltS23_boxOk 6 ⟨4019, 4035, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_72 :
    ltS23_boxOk 6 ⟨4035, 4051, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_73 :
    ltS23_boxOk 6 ⟨4051, 4067, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_74 :
    ltS23_boxOk 6 ⟨4067, 4083, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_75 :
    ltS23_boxOk 6 ⟨4083, 4099, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_76 :
    ltS23_boxOk 6 ⟨4099, 4115, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_77 :
    ltS23_boxOk 6 ⟨4115, 4131, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_78 :
    ltS23_boxOk 6 ⟨4131, 4147, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_79 :
    ltS23_boxOk 6 ⟨4147, 4163, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_80 :
    ltS23_boxOk 6 ⟨4163, 4179, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_81 :
    ltS23_boxOk 6 ⟨4179, 4195, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_82 :
    ltS23_boxOk 6 ⟨4195, 4211, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_83 :
    ltS23_boxOk 6 ⟨4211, 4227, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_84 :
    ltS23_boxOk 6 ⟨4227, 4243, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_85 :
    ltS23_boxOk 6 ⟨4243, 4259, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_86 :
    ltS23_boxOk 6 ⟨4259, 4275, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_87 :
    ltS23_boxOk 6 ⟨4275, 4291, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_88 :
    ltS23_boxOk 6 ⟨4291, 4307, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_89 :
    ltS23_boxOk 6 ⟨4307, 4323, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_90 :
    ltS23_boxOk 6 ⟨4323, 4339, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_91 :
    ltS23_boxOk 6 ⟨4339, 4355, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_92 :
    ltS23_boxOk 6 ⟨4355, 4371, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_93 :
    ltS23_boxOk 6 ⟨4371, 4387, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_94 :
    ltS23_boxOk 6 ⟨4387, 4403, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_95 :
    ltS23_boxOk 6 ⟨4403, 4419, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_96 :
    ltS23_boxOk 6 ⟨4419, 4435, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_97 :
    ltS23_boxOk 6 ⟨4435, 4451, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_98 :
    ltS23_boxOk 6 ⟨4451, 4459, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_99 :
    ltS23_boxOk 6 ⟨4459, 4467, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_100 :
    ltS23_boxOk 6 ⟨4467, 4475, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_101 :
    ltS23_boxOk 6 ⟨4475, 4483, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_102 :
    ltS23_boxOk 6 ⟨4483, 4491, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_103 :
    ltS23_boxOk 6 ⟨4491, 4499, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_104 :
    ltS23_boxOk 6 ⟨4499, 4507, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_105 :
    ltS23_boxOk 6 ⟨4507, 4515, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_106 :
    ltS23_boxOk 6 ⟨4515, 4523, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_107 :
    ltS23_boxOk 6 ⟨4523, 4531, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_108 :
    ltS23_boxOk 6 ⟨4531, 4539, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_109 :
    ltS23_boxOk 6 ⟨4539, 4547, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_110 :
    ltS23_boxOk 6 ⟨4547, 4555, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_111 :
    ltS23_boxOk 6 ⟨4555, 4563, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_112 :
    ltS23_boxOk 6 ⟨4563, 4571, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_113 :
    ltS23_boxOk 6 ⟨4571, 4579, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_114 :
    ltS23_boxOk 6 ⟨4579, 4587, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_115 :
    ltS23_boxOk 6 ⟨4587, 4595, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_116 :
    ltS23_boxOk 6 ⟨4595, 4603, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_117 :
    ltS23_boxOk 6 ⟨4603, 4611, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_118 :
    ltS23_boxOk 6 ⟨4611, 4619, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_119 :
    ltS23_boxOk 6 ⟨4619, 4627, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_120 :
    ltS23_boxOk 6 ⟨4627, 4635, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_121 :
    ltS23_boxOk 6 ⟨4635, 4643, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_122 :
    ltS23_boxOk 6 ⟨4643, 4651, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_123 :
    ltS23_boxOk 6 ⟨4651, 4659, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_124 :
    ltS23_boxOk 6 ⟨4659, 4667, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_125 :
    ltS23_boxOk 6 ⟨4667, 4675, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_126 :
    ltS23_boxOk 6 ⟨4675, 4683, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_127 :
    ltS23_boxOk 6 ⟨4683, 4691, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_128 :
    ltS23_boxOk 6 ⟨4691, 4699, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_129 :
    ltS23_boxOk 6 ⟨4699, 4707, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_130 :
    ltS23_boxOk 6 ⟨4707, 4715, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_131 :
    ltS23_boxOk 6 ⟨4715, 4723, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_132 :
    ltS23_boxOk 6 ⟨4723, 4731, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_133 :
    ltS23_boxOk 6 ⟨4731, 4739, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_134 :
    ltS23_boxOk 6 ⟨4739, 4747, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_135 :
    ltS23_boxOk 6 ⟨4747, 4755, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_136 :
    ltS23_boxOk 6 ⟨4755, 4763, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_137 :
    ltS23_boxOk 6 ⟨4763, 4771, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_138 :
    ltS23_boxOk 6 ⟨4771, 4779, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_139 :
    ltS23_boxOk 6 ⟨4779, 4787, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_140 :
    ltS23_boxOk 6 ⟨4787, 4795, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_141 :
    ltS23_boxOk 6 ⟨4795, 4803, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_142 :
    ltS23_boxOk 6 ⟨4803, 4811, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_143 :
    ltS23_boxOk 6 ⟨4811, 4819, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_144 :
    ltS23_boxOk 6 ⟨4819, 4827, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_145 :
    ltS23_boxOk 6 ⟨4827, 4835, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_146 :
    ltS23_boxOk 6 ⟨4835, 4843, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_147 :
    ltS23_boxOk 6 ⟨4843, 4847, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_148 :
    ltS23_boxOk 6 ⟨4847, 4851, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_149 :
    ltS23_boxOk 6 ⟨4851, 4855, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_150 :
    ltS23_boxOk 6 ⟨4855, 4859, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_151 :
    ltS23_boxOk 6 ⟨4859, 4863, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_152 :
    ltS23_boxOk 6 ⟨4863, 4867, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_153 :
    ltS23_boxOk 6 ⟨4867, 4871, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_154 :
    ltS23_boxOk 6 ⟨4871, 4875, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_155 :
    ltS23_boxOk 6 ⟨4875, 4879, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_156 :
    ltS23_boxOk 6 ⟨4879, 4883, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_157 :
    ltS23_boxOk 6 ⟨4883, 4887, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_158 :
    ltS23_boxOk 6 ⟨4887, 4891, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_159 :
    ltS23_boxOk 6 ⟨4891, 4895, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_160 :
    ltS23_boxOk 6 ⟨4895, 4899, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_161 :
    ltS23_boxOk 6 ⟨4899, 4903, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_162 :
    ltS23_boxOk 6 ⟨4903, 4907, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_163 :
    ltS23_boxOk 6 ⟨4907, 4911, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_164 :
    ltS23_boxOk 6 ⟨4911, 4915, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_165 :
    ltS23_boxOk 6 ⟨4915, 4919, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_166 :
    ltS23_boxOk 6 ⟨4919, 4923, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_167 :
    ltS23_boxOk 6 ⟨4923, 4927, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_168 :
    ltS23_boxOk 6 ⟨4927, 4931, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_169 :
    ltS23_boxOk 6 ⟨4931, 4935, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_170 :
    ltS23_boxOk 6 ⟨4935, 4939, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_171 :
    ltS23_boxOk 6 ⟨4939, 4943, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_172 :
    ltS23_boxOk 6 ⟨4943, 4947, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_173 :
    ltS23_boxOk 6 ⟨4947, 4951, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_174 :
    ltS23_boxOk 6 ⟨4951, 4955, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_175 :
    ltS23_boxOk 6 ⟨4955, 4959, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_176 :
    ltS23_boxOk 6 ⟨4959, 4963, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_177 :
    ltS23_boxOk 6 ⟨4963, 4967, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_178 :
    ltS23_boxOk 6 ⟨4967, 4971, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_179 :
    ltS23_boxOk 6 ⟨4971, 4975, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_180 :
    ltS23_boxOk 6 ⟨4975, 4977, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_181 :
    ltS23_boxOk 6 ⟨4977, 4979, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_182 :
    ltS23_boxOk 6 ⟨4979, 4981, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_183 :
    ltS23_boxOk 6 ⟨4981, 4983, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_184 :
    ltS23_boxOk 6 ⟨4983, 4985, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_185 :
    ltS23_boxOk 6 ⟨4985, 4987, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_186 :
    ltS23_boxOk 6 ⟨4987, 4989, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_187 :
    ltS23_boxOk 6 ⟨4989, 4991, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_188 :
    ltS23_boxOk 6 ⟨4991, 4993, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_189 :
    ltS23_boxOk 6 ⟨4993, 4995, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_190 :
    ltS23_boxOk 6 ⟨4995, 4997, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_191 :
    ltS23_boxOk 6 ⟨4997, 4999, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_192 :
    ltS23_boxOk 6 ⟨4999, 5001, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_193 :
    ltS23_boxOk 6 ⟨5001, 5003, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_194 :
    ltS23_boxOk 6 ⟨5003, 5005, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_195 :
    ltS23_boxOk 6 ⟨5005, 5007, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_196 :
    ltS23_boxOk 6 ⟨5007, 5009, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_197 :
    ltS23_boxOk 6 ⟨5009, 5011, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_198 :
    ltS23_boxOk 6 ⟨5011, 5013, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_199 :
    ltS23_boxOk 6 ⟨5013, 5015, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_200 :
    ltS23_boxOk 6 ⟨5015, 5017, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_201 :
    ltS23_boxOk 6 ⟨5017, 5019, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_202 :
    ltS23_boxOk 6 ⟨5019, 5021, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_203 :
    ltS23_boxOk 6 ⟨5021, 5023, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_204 :
    ltS23_boxOk 6 ⟨5023, 5025, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_205 :
    ltS23_boxOk 6 ⟨5025, 5027, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_206 :
    ltS23_boxOk 6 ⟨5027, 5029, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_207 :
    ltS23_boxOk 6 ⟨5029, 5031, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_208 :
    ltS23_boxOk 6 ⟨5031, 5033, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_209 :
    ltS23_boxOk 6 ⟨5033, 5037, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_210 :
    ltS23_boxOk 6 ⟨5037, 5041, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_211 :
    ltS23_boxOk 6 ⟨5041, 5045, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_212 :
    ltS23_boxOk 6 ⟨5045, 5049, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_213 :
    ltS23_boxOk 6 ⟨5049, 5053, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_214 :
    ltS23_boxOk 6 ⟨5053, 5057, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_215 :
    ltS23_boxOk 6 ⟨5057, 5061, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_216 :
    ltS23_boxOk 6 ⟨5061, 5065, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_217 :
    ltS23_boxOk 6 ⟨5065, 5069, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_218 :
    ltS23_boxOk 6 ⟨5069, 5073, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_219 :
    ltS23_boxOk 6 ⟨5073, 5077, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_220 :
    ltS23_boxOk 6 ⟨5077, 5081, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_221 :
    ltS23_boxOk 6 ⟨5081, 5085, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_222 :
    ltS23_boxOk 6 ⟨5085, 5089, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_223 :
    ltS23_boxOk 6 ⟨5089, 5093, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_224 :
    ltS23_boxOk 6 ⟨5093, 5097, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_225 :
    ltS23_boxOk 6 ⟨5097, 5101, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_226 :
    ltS23_boxOk 6 ⟨5101, 5105, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_227 :
    ltS23_boxOk 6 ⟨5105, 5109, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_228 :
    ltS23_boxOk 6 ⟨5109, 5113, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_229 :
    ltS23_boxOk 6 ⟨5113, 5117, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_230 :
    ltS23_boxOk 6 ⟨5117, 5121, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_231 :
    ltS23_boxOk 6 ⟨5121, 5125, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_232 :
    ltS23_boxOk 6 ⟨5125, 5129, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_233 :
    ltS23_boxOk 6 ⟨5129, 5133, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_234 :
    ltS23_boxOk 6 ⟨5133, 5137, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_235 :
    ltS23_boxOk 6 ⟨5137, 5141, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_236 :
    ltS23_boxOk 6 ⟨5141, 5145, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_237 :
    ltS23_boxOk 6 ⟨5145, 5149, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_238 :
    ltS23_boxOk 6 ⟨5149, 5153, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_239 :
    ltS23_boxOk 6 ⟨5153, 5157, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_240 :
    ltS23_boxOk 6 ⟨5157, 5165, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_241 :
    ltS23_boxOk 6 ⟨5165, 5173, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_242 :
    ltS23_boxOk 6 ⟨5173, 5181, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_243 :
    ltS23_boxOk 6 ⟨5181, 5189, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_244 :
    ltS23_boxOk 6 ⟨5189, 5197, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_245 :
    ltS23_boxOk 6 ⟨5197, 5205, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_246 :
    ltS23_boxOk 6 ⟨5205, 5213, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_247 :
    ltS23_boxOk 6 ⟨5213, 5221, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_248 :
    ltS23_boxOk 6 ⟨5221, 5229, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_249 :
    ltS23_boxOk 6 ⟨5229, 5237, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_250 :
    ltS23_boxOk 6 ⟨5237, 5245, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_251 :
    ltS23_boxOk 6 ⟨5245, 5253, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_252 :
    ltS23_boxOk 6 ⟨5253, 5261, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_253 :
    ltS23_boxOk 6 ⟨5261, 5269, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_254 :
    ltS23_boxOk 6 ⟨5269, 5277, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_255 :
    ltS23_boxOk 6 ⟨5277, 5285, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_256 :
    ltS23_boxOk 6 ⟨5285, 5293, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_257 :
    ltS23_boxOk 6 ⟨5293, 5301, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_258 :
    ltS23_boxOk 6 ⟨5301, 5309, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_259 :
    ltS23_boxOk 6 ⟨5309, 5317, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_260 :
    ltS23_boxOk 6 ⟨5317, 5325, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_261 :
    ltS23_boxOk 6 ⟨5325, 5333, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_262 :
    ltS23_boxOk 6 ⟨5333, 5341, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_263 :
    ltS23_boxOk 6 ⟨5341, 5349, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_264 :
    ltS23_boxOk 6 ⟨5349, 5357, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_265 :
    ltS23_boxOk 6 ⟨5357, 5365, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_266 :
    ltS23_boxOk 6 ⟨5365, 5373, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_267 :
    ltS23_boxOk 6 ⟨5373, 5381, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_268 :
    ltS23_boxOk 6 ⟨5381, 5389, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_269 :
    ltS23_boxOk 6 ⟨5389, 5397, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_270 :
    ltS23_boxOk 6 ⟨5397, 5405, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_271 :
    ltS23_boxOk 6 ⟨5405, 5413, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_272 :
    ltS23_boxOk 6 ⟨5413, 5421, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_273 :
    ltS23_boxOk 6 ⟨5421, 5429, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_274 :
    ltS23_boxOk 6 ⟨5429, 5445, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_275 :
    ltS23_boxOk 6 ⟨5445, 5461, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_276 :
    ltS23_boxOk 6 ⟨5461, 5477, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_277 :
    ltS23_boxOk 6 ⟨5477, 5493, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_278 :
    ltS23_boxOk 6 ⟨5493, 5509, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_279 :
    ltS23_boxOk 6 ⟨5509, 5525, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_280 :
    ltS23_boxOk 6 ⟨5525, 5541, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_281 :
    ltS23_boxOk 6 ⟨5541, 5557, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_282 :
    ltS23_boxOk 6 ⟨5557, 5573, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_283 :
    ltS23_boxOk 6 ⟨5573, 5589, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_284 :
    ltS23_boxOk 6 ⟨5589, 5605, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_285 :
    ltS23_boxOk 6 ⟨5605, 5621, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_286 :
    ltS23_boxOk 6 ⟨5621, 5637, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_287 :
    ltS23_boxOk 6 ⟨5637, 5653, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_288 :
    ltS23_boxOk 6 ⟨5653, 5669, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_289 :
    ltS23_boxOk 6 ⟨5669, 5685, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_290 :
    ltS23_boxOk 6 ⟨5685, 5701, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_291 :
    ltS23_boxOk 6 ⟨5701, 5717, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_292 :
    ltS23_boxOk 6 ⟨5717, 5733, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_293 :
    ltS23_boxOk 6 ⟨5733, 5749, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_294 :
    ltS23_boxOk 6 ⟨5749, 5765, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_295 :
    ltS23_boxOk 6 ⟨5765, 5781, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_296 :
    ltS23_boxOk 6 ⟨5781, 5797, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_297 :
    ltS23_boxOk 6 ⟨5797, 5813, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_298 :
    ltS23_boxOk 6 ⟨5813, 5829, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_299 :
    ltS23_boxOk 6 ⟨5829, 5845, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_300 :
    ltS23_boxOk 6 ⟨5845, 5861, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_301 :
    ltS23_boxOk 6 ⟨5861, 5877, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_302 :
    ltS23_boxOk 6 ⟨5877, 5893, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_303 :
    ltS23_boxOk 6 ⟨5893, 5909, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_304 :
    ltS23_boxOk 6 ⟨5909, 5925, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_305 :
    ltS23_boxOk 6 ⟨5925, 5941, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_306 :
    ltS23_boxOk 6 ⟨5941, 5957, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_307 :
    ltS23_boxOk 6 ⟨5957, 5973, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_308 :
    ltS23_boxOk 6 ⟨5973, 5989, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_309 :
    ltS23_boxOk 6 ⟨5989, 6005, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_310 :
    ltS23_boxOk 6 ⟨6005, 6021, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_311 :
    ltS23_boxOk 6 ⟨6021, 6037, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_312 :
    ltS23_boxOk 6 ⟨6037, 6053, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_313 :
    ltS23_boxOk 6 ⟨6053, 6085, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_314 :
    ltS23_boxOk 6 ⟨6085, 6117, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_315 :
    ltS23_boxOk 6 ⟨6117, 6149, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_316 :
    ltS23_boxOk 6 ⟨6149, 6181, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_317 :
    ltS23_boxOk 6 ⟨6181, 6213, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_318 :
    ltS23_boxOk 6 ⟨6213, 6245, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_319 :
    ltS23_boxOk 6 ⟨6245, 6277, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_320 :
    ltS23_boxOk 6 ⟨6277, 6309, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_321 :
    ltS23_boxOk 6 ⟨6309, 6341, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_322 :
    ltS23_boxOk 6 ⟨6341, 6373, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_323 :
    ltS23_boxOk 6 ⟨6373, 6405, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_324 :
    ltS23_boxOk 6 ⟨6405, 6437, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_325 :
    ltS23_boxOk 6 ⟨6437, 6469, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_326 :
    ltS23_boxOk 6 ⟨6469, 6501, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_327 :
    ltS23_boxOk 6 ⟨6501, 6533, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_328 :
    ltS23_boxOk 6 ⟨6533, 6565, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_329 :
    ltS23_boxOk 6 ⟨6565, 6597, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_330 :
    ltS23_boxOk 6 ⟨6597, 6629, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_331 :
    ltS23_boxOk 6 ⟨6629, 6661, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_332 :
    ltS23_boxOk 6 ⟨6661, 6693, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_333 :
    ltS23_boxOk 6 ⟨6693, 6725, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_334 :
    ltS23_boxOk 6 ⟨6725, 6757, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_335 :
    ltS23_boxOk 6 ⟨6757, 6789, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_336 :
    ltS23_boxOk 6 ⟨6789, 6821, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_337 :
    ltS23_boxOk 6 ⟨6821, 6853, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_338 :
    ltS23_boxOk 6 ⟨6853, 6885, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_339 :
    ltS23_boxOk 6 ⟨6885, 6917, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_340 :
    ltS23_boxOk 6 ⟨6917, 6949, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_341 :
    ltS23_boxOk 6 ⟨6949, 6981, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_342 :
    ltS23_boxOk 6 ⟨6981, 7013, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_343 :
    ltS23_boxOk 6 ⟨7013, 7045, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_344 :
    ltS23_boxOk 6 ⟨7045, 7077, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_345 :
    ltS23_boxOk 6 ⟨7077, 7109, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_346 :
    ltS23_boxOk 6 ⟨7109, 7141, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_347 :
    ltS23_boxOk 6 ⟨7141, 7205, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_348 :
    ltS23_boxOk 6 ⟨7205, 7269, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_349 :
    ltS23_boxOk 6 ⟨7269, 7333, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_350 :
    ltS23_boxOk 6 ⟨7333, 7397, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_351 :
    ltS23_boxOk 6 ⟨7397, 7461, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_352 :
    ltS23_boxOk 6 ⟨7461, 7525, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_353 :
    ltS23_boxOk 6 ⟨7525, 7589, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_354 :
    ltS23_boxOk 6 ⟨7589, 7653, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_355 :
    ltS23_boxOk 6 ⟨7653, 7717, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_356 :
    ltS23_boxOk 6 ⟨7717, 7781, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_357 :
    ltS23_boxOk 6 ⟨7781, 7845, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_358 :
    ltS23_boxOk 6 ⟨7845, 7909, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_359 :
    ltS23_boxOk 6 ⟨7909, 7973, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_360 :
    ltS23_boxOk 6 ⟨7973, 8037, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_361 :
    ltS23_boxOk 6 ⟨8037, 8101, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_362 :
    ltS23_boxOk 6 ⟨8101, 8165, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_363 :
    ltS23_boxOk 6 ⟨8165, 8229, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_364 :
    ltS23_boxOk 6 ⟨8229, 8293, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_365 :
    ltS23_boxOk 6 ⟨8293, 8357, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_366 :
    ltS23_boxOk 6 ⟨8357, 8421, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_367 :
    ltS23_boxOk 6 ⟨8421, 8485, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_368 :
    ltS23_boxOk 6 ⟨8485, 8549, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_369 :
    ltS23_boxOk 6 ⟨8549, 8613, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_370 :
    ltS23_boxOk 6 ⟨8613, 8677, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_371 :
    ltS23_boxOk 6 ⟨8677, 8741, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_372 :
    ltS23_boxOk 6 ⟨8741, 8805, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_373 :
    ltS23_boxOk 6 ⟨8805, 8869, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_374 :
    ltS23_boxOk 6 ⟨8869, 8997, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_375 :
    ltS23_boxOk 6 ⟨8997, 9125, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_376 :
    ltS23_boxOk 6 ⟨9125, 9253, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_377 :
    ltS23_boxOk 6 ⟨9253, 9381, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_378 :
    ltS23_boxOk 6 ⟨9381, 9509, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_379 :
    ltS23_boxOk 6 ⟨9509, 9637, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_380 :
    ltS23_boxOk 6 ⟨9637, 9765, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_381 :
    ltS23_boxOk 6 ⟨9765, 9893, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_382 :
    ltS23_boxOk 6 ⟨9893, 10021, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_383 :
    ltS23_boxOk 6 ⟨10021, 10149, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_384 :
    ltS23_boxOk 6 ⟨10149, 10277, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_385 :
    ltS23_boxOk 6 ⟨10277, 10405, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_386 :
    ltS23_boxOk 6 ⟨10405, 10533, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_387 :
    ltS23_boxOk 6 ⟨10533, 10661, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_388 :
    ltS23_boxOk 6 ⟨10661, 10789, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_389 :
    ltS23_boxOk 6 ⟨10789, 10917, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_390 :
    ltS23_boxOk 6 ⟨10917, 11045, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_391 :
    ltS23_boxOk 6 ⟨11045, 11173, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_392 :
    ltS23_boxOk 6 ⟨11173, 11301, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_393 :
    ltS23_boxOk 6 ⟨11301, 11429, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_394 :
    ltS23_boxOk 6 ⟨11429, 11557, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_395 :
    ltS23_boxOk 6 ⟨11557, 11685, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_396 :
    ltS23_boxOk 6 ⟨11685, 11813, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_397 :
    ltS23_boxOk 6 ⟨11813, 12069, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_398 :
    ltS23_boxOk 6 ⟨12069, 12325, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_399 :
    ltS23_boxOk 6 ⟨12325, 12581, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_400 :
    ltS23_boxOk 6 ⟨12581, 12837, 512, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_401 :
    ltS23_boxOk 6 ⟨12837, 13093, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_402 :
    ltS23_boxOk 6 ⟨13093, 13349, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_403 :
    ltS23_boxOk 6 ⟨13349, 13605, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_404 :
    ltS23_boxOk 6 ⟨13605, 13861, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_405 :
    ltS23_boxOk 6 ⟨13861, 14117, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_406 :
    ltS23_boxOk 6 ⟨14117, 14373, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_407 :
    ltS23_boxOk 6 ⟨14373, 14629, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_408 :
    ltS23_boxOk 6 ⟨14629, 14885, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_409 :
    ltS23_boxOk 6 ⟨14885, 15141, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_410 :
    ltS23_boxOk 6 ⟨15141, 15397, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_411 :
    ltS23_boxOk 6 ⟨15397, 15653, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_412 :
    ltS23_boxOk 6 ⟨15653, 15909, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_413 :
    ltS23_boxOk 6 ⟨15909, 16165, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_414 :
    ltS23_boxOk 6 ⟨16165, 16421, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_415 :
    ltS23_boxOk 6 ⟨16421, 16677, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_416 :
    ltS23_boxOk 6 ⟨16677, 16933, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_417 :
    ltS23_boxOk 6 ⟨16933, 17189, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_418 :
    ltS23_boxOk 6 ⟨17189, 17701, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_419 :
    ltS23_boxOk 6 ⟨17701, 18213, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_420 :
    ltS23_boxOk 6 ⟨18213, 18725, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_421 :
    ltS23_boxOk 6 ⟨18725, 19237, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_422 :
    ltS23_boxOk 6 ⟨19237, 19749, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_423 :
    ltS23_boxOk 6 ⟨19749, 20261, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_424 :
    ltS23_boxOk 6 ⟨20261, 20773, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_425 :
    ltS23_boxOk 6 ⟨20773, 21285, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_426 :
    ltS23_boxOk 6 ⟨21285, 21797, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_427 :
    ltS23_boxOk 6 ⟨21797, 22309, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_428 :
    ltS23_boxOk 6 ⟨22309, 22821, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_429 :
    ltS23_boxOk 6 ⟨22821, 23333, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_430 :
    ltS23_boxOk 6 ⟨23333, 23845, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_431 :
    ltS23_boxOk 6 ⟨23845, 24357, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_432 :
    ltS23_boxOk 6 ⟨24357, 24869, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_433 :
    ltS23_boxOk 6 ⟨24869, 25381, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_434 :
    ltS23_boxOk 6 ⟨25381, 25893, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_435 :
    ltS23_boxOk 6 ⟨25893, 26405, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_436 :
    ltS23_boxOk 6 ⟨26405, 26917, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_437 :
    ltS23_boxOk 6 ⟨26917, 27429, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_438 :
    ltS23_boxOk 6 ⟨27429, 27941, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_439 :
    ltS23_boxOk 6 ⟨27941, 28965, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_440 :
    ltS23_boxOk 6 ⟨57930, 59685, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_441 :
    ltS23_boxOk 6 ⟨59685, 61440, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      3875 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      7 1 (ltS23_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_59 <|
  hr
private theorem ltS23_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      4627 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      3875 512 (ltS23_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_119 <|
  hr
private theorem ltS23_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      4975 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      4627 512 (ltS23_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_179 <|
  hr
private theorem ltS23_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      5157 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      4975 512 (ltS23_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_239 <|
  hr
private theorem ltS23_sp6_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      5845 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      5157 512 (ltS23_sp6_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_299 <|
  hr
private theorem ltS23_sp6_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      7973 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      5845 512 (ltS23_sp6_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_359 <|
  hr
private theorem ltS23_sp6_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      18213 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      7973 512 (ltS23_sp6_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_419 <|
  hr
private theorem ltS23_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      18213 512 ltS23_sp6_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp6_441 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS23_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      6 60 1
      7 1 ltS23_sp6_boxes = true :=
  ltS23_sp6_ok_s0 <|
  ltS23_sp6_ok_s1 <|
  ltS23_sp6_ok_s2 <|
  ltS23_sp6_ok_s3 <|
  ltS23_sp6_ok_s4 <|
  ltS23_sp6_ok_s5 <|
  ltS23_sp6_ok_s6 <|
  ltS23_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
