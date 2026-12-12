/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS26Core

/-!
# Single Spin Chunk 6 for `[0.505325, 0.505550] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `ltS26` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS26_sp14_0 :
    ltS26_boxOk 14 ⟨3840, 3841, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_1 :
    ltS26_boxOk 14 ⟨3841, 3843, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_2 :
    ltS26_boxOk 14 ⟨3843, 3845, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_3 :
    ltS26_boxOk 14 ⟨3845, 3847, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_4 :
    ltS26_boxOk 14 ⟨3847, 3851, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_5 :
    ltS26_boxOk 14 ⟨3851, 3855, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_6 :
    ltS26_boxOk 14 ⟨3855, 3859, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_7 :
    ltS26_boxOk 14 ⟨3859, 3863, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_8 :
    ltS26_boxOk 14 ⟨3863, 3867, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_9 :
    ltS26_boxOk 14 ⟨3867, 3871, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_10 :
    ltS26_boxOk 14 ⟨3871, 3875, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_11 :
    ltS26_boxOk 14 ⟨3875, 3879, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_12 :
    ltS26_boxOk 14 ⟨3879, 3883, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_13 :
    ltS26_boxOk 14 ⟨3883, 3887, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_14 :
    ltS26_boxOk 14 ⟨3887, 3891, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_15 :
    ltS26_boxOk 14 ⟨3891, 3895, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_16 :
    ltS26_boxOk 14 ⟨3895, 3903, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_17 :
    ltS26_boxOk 14 ⟨3903, 3911, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_18 :
    ltS26_boxOk 14 ⟨3911, 3919, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_19 :
    ltS26_boxOk 14 ⟨3919, 3927, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_20 :
    ltS26_boxOk 14 ⟨3927, 3935, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_21 :
    ltS26_boxOk 14 ⟨3935, 3943, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_22 :
    ltS26_boxOk 14 ⟨3943, 3951, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_23 :
    ltS26_boxOk 14 ⟨3951, 3959, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_24 :
    ltS26_boxOk 14 ⟨3959, 3967, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_25 :
    ltS26_boxOk 14 ⟨3967, 3975, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_26 :
    ltS26_boxOk 14 ⟨3975, 3983, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_27 :
    ltS26_boxOk 14 ⟨3983, 3991, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_28 :
    ltS26_boxOk 14 ⟨3991, 3999, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_29 :
    ltS26_boxOk 14 ⟨3999, 4007, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_30 :
    ltS26_boxOk 14 ⟨4007, 4015, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_31 :
    ltS26_boxOk 14 ⟨4015, 4023, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_32 :
    ltS26_boxOk 14 ⟨4023, 4031, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_33 :
    ltS26_boxOk 14 ⟨4031, 4039, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_34 :
    ltS26_boxOk 14 ⟨4039, 4047, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_35 :
    ltS26_boxOk 14 ⟨4047, 4055, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_36 :
    ltS26_boxOk 14 ⟨4055, 4063, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_37 :
    ltS26_boxOk 14 ⟨4063, 4071, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_38 :
    ltS26_boxOk 14 ⟨4071, 4079, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_39 :
    ltS26_boxOk 14 ⟨4079, 4087, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_40 :
    ltS26_boxOk 14 ⟨4087, 4095, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_41 :
    ltS26_boxOk 14 ⟨4095, 4103, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_42 :
    ltS26_boxOk 14 ⟨4103, 4111, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_43 :
    ltS26_boxOk 14 ⟨4111, 4119, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_44 :
    ltS26_boxOk 14 ⟨4119, 4127, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_45 :
    ltS26_boxOk 14 ⟨4127, 4135, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_46 :
    ltS26_boxOk 14 ⟨4135, 4143, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_47 :
    ltS26_boxOk 14 ⟨4143, 4151, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_48 :
    ltS26_boxOk 14 ⟨4151, 4159, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_49 :
    ltS26_boxOk 14 ⟨4159, 4167, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_50 :
    ltS26_boxOk 14 ⟨4167, 4175, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_51 :
    ltS26_boxOk 14 ⟨4175, 4183, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_52 :
    ltS26_boxOk 14 ⟨4183, 4191, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_53 :
    ltS26_boxOk 14 ⟨4191, 4199, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_54 :
    ltS26_boxOk 14 ⟨4199, 4215, 256, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_55 :
    ltS26_boxOk 14 ⟨4215, 4231, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_56 :
    ltS26_boxOk 14 ⟨4231, 4247, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_57 :
    ltS26_boxOk 14 ⟨4247, 4263, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_58 :
    ltS26_boxOk 14 ⟨4263, 4279, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_59 :
    ltS26_boxOk 14 ⟨4279, 4295, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_60 :
    ltS26_boxOk 14 ⟨4295, 4311, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_61 :
    ltS26_boxOk 14 ⟨4311, 4327, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_62 :
    ltS26_boxOk 14 ⟨4327, 4343, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_63 :
    ltS26_boxOk 14 ⟨4343, 4359, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_64 :
    ltS26_boxOk 14 ⟨4359, 4375, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_65 :
    ltS26_boxOk 14 ⟨4375, 4391, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_66 :
    ltS26_boxOk 14 ⟨4391, 4407, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_67 :
    ltS26_boxOk 14 ⟨4407, 4423, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_68 :
    ltS26_boxOk 14 ⟨4423, 4439, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_69 :
    ltS26_boxOk 14 ⟨4439, 4455, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_70 :
    ltS26_boxOk 14 ⟨4455, 4471, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_71 :
    ltS26_boxOk 14 ⟨4471, 4487, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_72 :
    ltS26_boxOk 14 ⟨4487, 4503, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_73 :
    ltS26_boxOk 14 ⟨4503, 4519, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_74 :
    ltS26_boxOk 14 ⟨4519, 4535, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_75 :
    ltS26_boxOk 14 ⟨4535, 4551, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_76 :
    ltS26_boxOk 14 ⟨4551, 4567, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_77 :
    ltS26_boxOk 14 ⟨4567, 4583, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_78 :
    ltS26_boxOk 14 ⟨4583, 4599, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_79 :
    ltS26_boxOk 14 ⟨4599, 4615, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_80 :
    ltS26_boxOk 14 ⟨4615, 4631, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_81 :
    ltS26_boxOk 14 ⟨4631, 4647, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_82 :
    ltS26_boxOk 14 ⟨4647, 4663, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_83 :
    ltS26_boxOk 14 ⟨4663, 4679, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_84 :
    ltS26_boxOk 14 ⟨4679, 4695, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_85 :
    ltS26_boxOk 14 ⟨4695, 4711, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_86 :
    ltS26_boxOk 14 ⟨4711, 4727, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_87 :
    ltS26_boxOk 14 ⟨4727, 4743, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_88 :
    ltS26_boxOk 14 ⟨4743, 4759, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_89 :
    ltS26_boxOk 14 ⟨4759, 4775, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_90 :
    ltS26_boxOk 14 ⟨4775, 4791, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_91 :
    ltS26_boxOk 14 ⟨4791, 4823, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_92 :
    ltS26_boxOk 14 ⟨4823, 4855, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_93 :
    ltS26_boxOk 14 ⟨4855, 4887, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_94 :
    ltS26_boxOk 14 ⟨4887, 4919, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_95 :
    ltS26_boxOk 14 ⟨4919, 4951, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_96 :
    ltS26_boxOk 14 ⟨4951, 4983, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_97 :
    ltS26_boxOk 14 ⟨4983, 5015, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_98 :
    ltS26_boxOk 14 ⟨5015, 5047, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_99 :
    ltS26_boxOk 14 ⟨5047, 5079, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_100 :
    ltS26_boxOk 14 ⟨5079, 5111, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_101 :
    ltS26_boxOk 14 ⟨5111, 5143, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_102 :
    ltS26_boxOk 14 ⟨5143, 5175, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_103 :
    ltS26_boxOk 14 ⟨5175, 5207, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_104 :
    ltS26_boxOk 14 ⟨5207, 5239, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_105 :
    ltS26_boxOk 14 ⟨5239, 5271, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_106 :
    ltS26_boxOk 14 ⟨5271, 5303, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_107 :
    ltS26_boxOk 14 ⟨5303, 5335, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_108 :
    ltS26_boxOk 14 ⟨5335, 5367, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_109 :
    ltS26_boxOk 14 ⟨5367, 5399, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_110 :
    ltS26_boxOk 14 ⟨5399, 5431, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_111 :
    ltS26_boxOk 14 ⟨5431, 5463, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_112 :
    ltS26_boxOk 14 ⟨5463, 5495, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_113 :
    ltS26_boxOk 14 ⟨5495, 5527, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_114 :
    ltS26_boxOk 14 ⟨5527, 5559, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_115 :
    ltS26_boxOk 14 ⟨5559, 5591, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_116 :
    ltS26_boxOk 14 ⟨5591, 5623, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_117 :
    ltS26_boxOk 14 ⟨5623, 5655, 256, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_118 :
    ltS26_boxOk 14 ⟨5655, 5687, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_119 :
    ltS26_boxOk 14 ⟨5687, 5751, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_120 :
    ltS26_boxOk 14 ⟨5751, 5815, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_121 :
    ltS26_boxOk 14 ⟨5815, 5879, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_122 :
    ltS26_boxOk 14 ⟨5879, 5943, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_123 :
    ltS26_boxOk 14 ⟨5943, 6007, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_124 :
    ltS26_boxOk 14 ⟨6007, 6071, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_125 :
    ltS26_boxOk 14 ⟨6071, 6135, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_126 :
    ltS26_boxOk 14 ⟨6135, 6199, 256, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_127 :
    ltS26_boxOk 14 ⟨6199, 6263, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_128 :
    ltS26_boxOk 14 ⟨6263, 6327, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_129 :
    ltS26_boxOk 14 ⟨6327, 6391, 256, 18, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_130 :
    ltS26_boxOk 14 ⟨6391, 6455, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_131 :
    ltS26_boxOk 14 ⟨6455, 6519, 256, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_132 :
    ltS26_boxOk 14 ⟨6519, 6583, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_133 :
    ltS26_boxOk 14 ⟨6583, 6647, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_134 :
    ltS26_boxOk 14 ⟨6647, 6711, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_135 :
    ltS26_boxOk 14 ⟨6711, 6775, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_136 :
    ltS26_boxOk 14 ⟨6775, 6839, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_137 :
    ltS26_boxOk 14 ⟨6839, 6903, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_138 :
    ltS26_boxOk 14 ⟨6903, 6967, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_139 :
    ltS26_boxOk 14 ⟨6967, 7031, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_140 :
    ltS26_boxOk 14 ⟨7031, 7095, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_141 :
    ltS26_boxOk 14 ⟨7095, 7159, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_142 :
    ltS26_boxOk 14 ⟨7159, 7287, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_143 :
    ltS26_boxOk 14 ⟨7287, 7415, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_144 :
    ltS26_boxOk 14 ⟨7415, 7543, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_145 :
    ltS26_boxOk 14 ⟨7543, 7671, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_146 :
    ltS26_boxOk 14 ⟨7671, 7799, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_147 :
    ltS26_boxOk 14 ⟨7799, 7927, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_148 :
    ltS26_boxOk 14 ⟨7927, 8055, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_149 :
    ltS26_boxOk 14 ⟨8055, 8183, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_150 :
    ltS26_boxOk 14 ⟨8183, 8311, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_151 :
    ltS26_boxOk 14 ⟨8311, 8439, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_152 :
    ltS26_boxOk 14 ⟨8439, 8567, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_153 :
    ltS26_boxOk 14 ⟨8567, 8695, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_154 :
    ltS26_boxOk 14 ⟨8695, 8823, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_155 :
    ltS26_boxOk 14 ⟨8823, 8951, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_156 :
    ltS26_boxOk 14 ⟨8951, 9079, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_157 :
    ltS26_boxOk 14 ⟨9079, 9207, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_158 :
    ltS26_boxOk 14 ⟨9207, 9335, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_159 :
    ltS26_boxOk 14 ⟨9335, 9463, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_160 :
    ltS26_boxOk 14 ⟨9463, 9591, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_161 :
    ltS26_boxOk 14 ⟨9591, 9719, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_162 :
    ltS26_boxOk 14 ⟨9719, 9847, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_163 :
    ltS26_boxOk 14 ⟨9847, 10103, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_164 :
    ltS26_boxOk 14 ⟨10103, 10359, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_165 :
    ltS26_boxOk 14 ⟨10359, 10615, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_166 :
    ltS26_boxOk 14 ⟨10615, 10871, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_167 :
    ltS26_boxOk 14 ⟨10871, 11127, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_168 :
    ltS26_boxOk 14 ⟨11127, 11383, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_169 :
    ltS26_boxOk 14 ⟨11383, 11639, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_170 :
    ltS26_boxOk 14 ⟨11639, 11895, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_171 :
    ltS26_boxOk 14 ⟨11895, 12151, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_172 :
    ltS26_boxOk 14 ⟨12151, 12407, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_173 :
    ltS26_boxOk 14 ⟨12407, 12663, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_174 :
    ltS26_boxOk 14 ⟨12663, 12919, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_175 :
    ltS26_boxOk 14 ⟨12919, 13175, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_176 :
    ltS26_boxOk 14 ⟨13175, 13431, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_177 :
    ltS26_boxOk 14 ⟨13431, 13687, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_178 :
    ltS26_boxOk 14 ⟨13687, 13943, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_179 :
    ltS26_boxOk 14 ⟨13943, 14199, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_180 :
    ltS26_boxOk 14 ⟨14199, 14455, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_181 :
    ltS26_boxOk 14 ⟨14455, 14711, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_182 :
    ltS26_boxOk 14 ⟨14711, 14967, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_183 :
    ltS26_boxOk 14 ⟨14967, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp14_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      14 60 1
      4295 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      14 60 1
      15 1 (ltS26_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_59 <|
  hr
private theorem ltS26_sp14_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      14 60 1
      5751 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      14 60 1
      4295 256 (ltS26_sp14_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_119 <|
  hr
private theorem ltS26_sp14_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      14 60 1
      14199 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      14 60 1
      5751 256 (ltS26_sp14_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_179 <|
  hr
private theorem ltS26_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      14 60 1
      14199 256 ltS26_sp14_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp14_183 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS26_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      14 60 1
      15 1 ltS26_sp14_boxes = true :=
  ltS26_sp14_ok_s0 <|
  ltS26_sp14_ok_s1 <|
  ltS26_sp14_ok_s2 <|
  ltS26_sp14_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
