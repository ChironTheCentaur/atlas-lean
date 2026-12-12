/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210aCore

/-!
# Single Spin Chunk 6 for `[0.505940, 0.505980] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `ltS210a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210a_sp14_0 :
    ltS210a_boxOk 14 ⟨3840, 3841, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_1 :
    ltS210a_boxOk 14 ⟨3841, 3843, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_2 :
    ltS210a_boxOk 14 ⟨3843, 3845, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_3 :
    ltS210a_boxOk 14 ⟨3845, 3847, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_4 :
    ltS210a_boxOk 14 ⟨3847, 3851, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_5 :
    ltS210a_boxOk 14 ⟨3851, 3855, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_6 :
    ltS210a_boxOk 14 ⟨3855, 3859, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_7 :
    ltS210a_boxOk 14 ⟨3859, 3863, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_8 :
    ltS210a_boxOk 14 ⟨3863, 3867, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_9 :
    ltS210a_boxOk 14 ⟨3867, 3871, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_10 :
    ltS210a_boxOk 14 ⟨3871, 3875, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_11 :
    ltS210a_boxOk 14 ⟨3875, 3879, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_12 :
    ltS210a_boxOk 14 ⟨3879, 3883, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_13 :
    ltS210a_boxOk 14 ⟨3883, 3887, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_14 :
    ltS210a_boxOk 14 ⟨3887, 3891, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_15 :
    ltS210a_boxOk 14 ⟨3891, 3895, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_16 :
    ltS210a_boxOk 14 ⟨3895, 3903, 256, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_17 :
    ltS210a_boxOk 14 ⟨3903, 3911, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_18 :
    ltS210a_boxOk 14 ⟨3911, 3919, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_19 :
    ltS210a_boxOk 14 ⟨3919, 3927, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_20 :
    ltS210a_boxOk 14 ⟨3927, 3935, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_21 :
    ltS210a_boxOk 14 ⟨3935, 3943, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_22 :
    ltS210a_boxOk 14 ⟨3943, 3951, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_23 :
    ltS210a_boxOk 14 ⟨3951, 3959, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_24 :
    ltS210a_boxOk 14 ⟨3959, 3967, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_25 :
    ltS210a_boxOk 14 ⟨3967, 3975, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_26 :
    ltS210a_boxOk 14 ⟨3975, 3983, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_27 :
    ltS210a_boxOk 14 ⟨3983, 3991, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_28 :
    ltS210a_boxOk 14 ⟨3991, 3999, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_29 :
    ltS210a_boxOk 14 ⟨3999, 4007, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_30 :
    ltS210a_boxOk 14 ⟨4007, 4015, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_31 :
    ltS210a_boxOk 14 ⟨4015, 4023, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_32 :
    ltS210a_boxOk 14 ⟨4023, 4031, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_33 :
    ltS210a_boxOk 14 ⟨4031, 4039, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_34 :
    ltS210a_boxOk 14 ⟨4039, 4047, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_35 :
    ltS210a_boxOk 14 ⟨4047, 4055, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_36 :
    ltS210a_boxOk 14 ⟨4055, 4063, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_37 :
    ltS210a_boxOk 14 ⟨4063, 4071, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_38 :
    ltS210a_boxOk 14 ⟨4071, 4079, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_39 :
    ltS210a_boxOk 14 ⟨4079, 4087, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_40 :
    ltS210a_boxOk 14 ⟨4087, 4095, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_41 :
    ltS210a_boxOk 14 ⟨4095, 4103, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_42 :
    ltS210a_boxOk 14 ⟨4103, 4111, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_43 :
    ltS210a_boxOk 14 ⟨4111, 4119, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_44 :
    ltS210a_boxOk 14 ⟨4119, 4127, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_45 :
    ltS210a_boxOk 14 ⟨4127, 4135, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_46 :
    ltS210a_boxOk 14 ⟨4135, 4143, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_47 :
    ltS210a_boxOk 14 ⟨4143, 4151, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_48 :
    ltS210a_boxOk 14 ⟨4151, 4159, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_49 :
    ltS210a_boxOk 14 ⟨4159, 4167, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_50 :
    ltS210a_boxOk 14 ⟨4167, 4175, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_51 :
    ltS210a_boxOk 14 ⟨4175, 4183, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_52 :
    ltS210a_boxOk 14 ⟨4183, 4191, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_53 :
    ltS210a_boxOk 14 ⟨4191, 4199, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_54 :
    ltS210a_boxOk 14 ⟨4199, 4207, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_55 :
    ltS210a_boxOk 14 ⟨4207, 4223, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_56 :
    ltS210a_boxOk 14 ⟨4223, 4239, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_57 :
    ltS210a_boxOk 14 ⟨4239, 4255, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_58 :
    ltS210a_boxOk 14 ⟨4255, 4271, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_59 :
    ltS210a_boxOk 14 ⟨4271, 4287, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_60 :
    ltS210a_boxOk 14 ⟨4287, 4303, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_61 :
    ltS210a_boxOk 14 ⟨4303, 4319, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_62 :
    ltS210a_boxOk 14 ⟨4319, 4335, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_63 :
    ltS210a_boxOk 14 ⟨4335, 4351, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_64 :
    ltS210a_boxOk 14 ⟨4351, 4367, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_65 :
    ltS210a_boxOk 14 ⟨4367, 4383, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_66 :
    ltS210a_boxOk 14 ⟨4383, 4399, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_67 :
    ltS210a_boxOk 14 ⟨4399, 4415, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_68 :
    ltS210a_boxOk 14 ⟨4415, 4431, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_69 :
    ltS210a_boxOk 14 ⟨4431, 4447, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_70 :
    ltS210a_boxOk 14 ⟨4447, 4463, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_71 :
    ltS210a_boxOk 14 ⟨4463, 4479, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_72 :
    ltS210a_boxOk 14 ⟨4479, 4495, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_73 :
    ltS210a_boxOk 14 ⟨4495, 4511, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_74 :
    ltS210a_boxOk 14 ⟨4511, 4527, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_75 :
    ltS210a_boxOk 14 ⟨4527, 4543, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_76 :
    ltS210a_boxOk 14 ⟨4543, 4559, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_77 :
    ltS210a_boxOk 14 ⟨4559, 4575, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_78 :
    ltS210a_boxOk 14 ⟨4575, 4591, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_79 :
    ltS210a_boxOk 14 ⟨4591, 4607, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_80 :
    ltS210a_boxOk 14 ⟨4607, 4623, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_81 :
    ltS210a_boxOk 14 ⟨4623, 4639, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_82 :
    ltS210a_boxOk 14 ⟨4639, 4655, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_83 :
    ltS210a_boxOk 14 ⟨4655, 4671, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_84 :
    ltS210a_boxOk 14 ⟨4671, 4687, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_85 :
    ltS210a_boxOk 14 ⟨4687, 4703, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_86 :
    ltS210a_boxOk 14 ⟨4703, 4719, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_87 :
    ltS210a_boxOk 14 ⟨4719, 4735, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_88 :
    ltS210a_boxOk 14 ⟨4735, 4751, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_89 :
    ltS210a_boxOk 14 ⟨4751, 4767, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_90 :
    ltS210a_boxOk 14 ⟨4767, 4783, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_91 :
    ltS210a_boxOk 14 ⟨4783, 4799, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_92 :
    ltS210a_boxOk 14 ⟨4799, 4831, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_93 :
    ltS210a_boxOk 14 ⟨4831, 4863, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_94 :
    ltS210a_boxOk 14 ⟨4863, 4895, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_95 :
    ltS210a_boxOk 14 ⟨4895, 4927, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_96 :
    ltS210a_boxOk 14 ⟨4927, 4959, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_97 :
    ltS210a_boxOk 14 ⟨4959, 4991, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_98 :
    ltS210a_boxOk 14 ⟨4991, 5023, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_99 :
    ltS210a_boxOk 14 ⟨5023, 5055, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_100 :
    ltS210a_boxOk 14 ⟨5055, 5087, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_101 :
    ltS210a_boxOk 14 ⟨5087, 5119, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_102 :
    ltS210a_boxOk 14 ⟨5119, 5151, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_103 :
    ltS210a_boxOk 14 ⟨5151, 5183, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_104 :
    ltS210a_boxOk 14 ⟨5183, 5215, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_105 :
    ltS210a_boxOk 14 ⟨5215, 5247, 256, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_106 :
    ltS210a_boxOk 14 ⟨5247, 5279, 256, 20, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_107 :
    ltS210a_boxOk 14 ⟨5279, 5311, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_108 :
    ltS210a_boxOk 14 ⟨5311, 5343, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_109 :
    ltS210a_boxOk 14 ⟨5343, 5375, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_110 :
    ltS210a_boxOk 14 ⟨5375, 5407, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_111 :
    ltS210a_boxOk 14 ⟨5407, 5439, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_112 :
    ltS210a_boxOk 14 ⟨5439, 5471, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_113 :
    ltS210a_boxOk 14 ⟨5471, 5503, 256, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_114 :
    ltS210a_boxOk 14 ⟨5503, 5535, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_115 :
    ltS210a_boxOk 14 ⟨5535, 5567, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_116 :
    ltS210a_boxOk 14 ⟨5567, 5599, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_117 :
    ltS210a_boxOk 14 ⟨5599, 5631, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_118 :
    ltS210a_boxOk 14 ⟨5631, 5663, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_119 :
    ltS210a_boxOk 14 ⟨5663, 5695, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_120 :
    ltS210a_boxOk 14 ⟨5695, 5759, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_121 :
    ltS210a_boxOk 14 ⟨5759, 5823, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_122 :
    ltS210a_boxOk 14 ⟨5823, 5887, 256, 19, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_123 :
    ltS210a_boxOk 14 ⟨5887, 5951, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_124 :
    ltS210a_boxOk 14 ⟨5951, 6015, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_125 :
    ltS210a_boxOk 14 ⟨6015, 6079, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_126 :
    ltS210a_boxOk 14 ⟨6079, 6143, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_127 :
    ltS210a_boxOk 14 ⟨6143, 6207, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_128 :
    ltS210a_boxOk 14 ⟨6207, 6271, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_129 :
    ltS210a_boxOk 14 ⟨6271, 6335, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_130 :
    ltS210a_boxOk 14 ⟨6335, 6399, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_131 :
    ltS210a_boxOk 14 ⟨6399, 6463, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_132 :
    ltS210a_boxOk 14 ⟨6463, 6527, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_133 :
    ltS210a_boxOk 14 ⟨6527, 6591, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_134 :
    ltS210a_boxOk 14 ⟨6591, 6655, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_135 :
    ltS210a_boxOk 14 ⟨6655, 6719, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_136 :
    ltS210a_boxOk 14 ⟨6719, 6783, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_137 :
    ltS210a_boxOk 14 ⟨6783, 6847, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_138 :
    ltS210a_boxOk 14 ⟨6847, 6911, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_139 :
    ltS210a_boxOk 14 ⟨6911, 6975, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_140 :
    ltS210a_boxOk 14 ⟨6975, 7039, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_141 :
    ltS210a_boxOk 14 ⟨7039, 7103, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_142 :
    ltS210a_boxOk 14 ⟨7103, 7167, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_143 :
    ltS210a_boxOk 14 ⟨7167, 7295, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_144 :
    ltS210a_boxOk 14 ⟨7295, 7423, 256, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_145 :
    ltS210a_boxOk 14 ⟨7423, 7551, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_146 :
    ltS210a_boxOk 14 ⟨7551, 7679, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_147 :
    ltS210a_boxOk 14 ⟨7679, 7807, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_148 :
    ltS210a_boxOk 14 ⟨7807, 7935, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_149 :
    ltS210a_boxOk 14 ⟨7935, 8063, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_150 :
    ltS210a_boxOk 14 ⟨8063, 8191, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_151 :
    ltS210a_boxOk 14 ⟨8191, 8319, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_152 :
    ltS210a_boxOk 14 ⟨8319, 8447, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_153 :
    ltS210a_boxOk 14 ⟨8447, 8575, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_154 :
    ltS210a_boxOk 14 ⟨8575, 8703, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_155 :
    ltS210a_boxOk 14 ⟨8703, 8831, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_156 :
    ltS210a_boxOk 14 ⟨8831, 8959, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_157 :
    ltS210a_boxOk 14 ⟨8959, 9087, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_158 :
    ltS210a_boxOk 14 ⟨9087, 9215, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_159 :
    ltS210a_boxOk 14 ⟨9215, 9343, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_160 :
    ltS210a_boxOk 14 ⟨9343, 9471, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_161 :
    ltS210a_boxOk 14 ⟨9471, 9599, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_162 :
    ltS210a_boxOk 14 ⟨9599, 9727, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_163 :
    ltS210a_boxOk 14 ⟨9727, 9855, 256, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_164 :
    ltS210a_boxOk 14 ⟨9855, 10111, 256, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_165 :
    ltS210a_boxOk 14 ⟨10111, 10367, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_166 :
    ltS210a_boxOk 14 ⟨10367, 10623, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_167 :
    ltS210a_boxOk 14 ⟨10623, 10879, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_168 :
    ltS210a_boxOk 14 ⟨10879, 11135, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_169 :
    ltS210a_boxOk 14 ⟨11135, 11391, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_170 :
    ltS210a_boxOk 14 ⟨11391, 11647, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_171 :
    ltS210a_boxOk 14 ⟨11647, 11903, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_172 :
    ltS210a_boxOk 14 ⟨11903, 12159, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_173 :
    ltS210a_boxOk 14 ⟨12159, 12415, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_174 :
    ltS210a_boxOk 14 ⟨12415, 12671, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_175 :
    ltS210a_boxOk 14 ⟨12671, 12927, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_176 :
    ltS210a_boxOk 14 ⟨12927, 13183, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_177 :
    ltS210a_boxOk 14 ⟨13183, 13439, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_178 :
    ltS210a_boxOk 14 ⟨13439, 13695, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_179 :
    ltS210a_boxOk 14 ⟨13695, 13951, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_180 :
    ltS210a_boxOk 14 ⟨13951, 14207, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_181 :
    ltS210a_boxOk 14 ⟨14207, 14463, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_182 :
    ltS210a_boxOk 14 ⟨14463, 14719, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_183 :
    ltS210a_boxOk 14 ⟨14719, 14975, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_184 :
    ltS210a_boxOk 14 ⟨14975, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210a_sp14_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      14 60 1
      4287 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      14 60 1
      15 1 (ltS210a_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_59 <|
  hr
private theorem ltS210a_sp14_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      14 60 1
      5695 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      14 60 1
      4287 256 (ltS210a_sp14_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_119 <|
  hr
private theorem ltS210a_sp14_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      14 60 1
      13951 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      14 60 1
      5695 256 (ltS210a_sp14_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_179 <|
  hr
private theorem ltS210a_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      14 60 1
      13951 256 ltS210a_sp14_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210a_sp14_184 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210a_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210a_m11 ltS210a_m11Col ltS210a_hsI
      14 60 1
      15 1 ltS210a_sp14_boxes = true :=
  ltS210a_sp14_ok_s0 <|
  ltS210a_sp14_ok_s1 <|
  ltS210a_sp14_ok_s2 <|
  ltS210a_sp14_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
