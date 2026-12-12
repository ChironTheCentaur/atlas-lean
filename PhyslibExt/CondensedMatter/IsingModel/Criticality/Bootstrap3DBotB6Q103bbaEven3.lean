/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbaCore

/-!
# Mixed Even Chunk 3 for `[0.518225,0.5184]x[1.396,1.39625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6q1_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bba_ev6_0 :
    b6q1_03bba_evBoxOk 6 ⟨3584, 3585, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_1 :
    b6q1_03bba_evBoxOk 6 ⟨3585, 3587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_2 :
    b6q1_03bba_evBoxOk 6 ⟨3587, 3589, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_3 :
    b6q1_03bba_evBoxOk 6 ⟨3589, 3591, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_4 :
    b6q1_03bba_evBoxOk 6 ⟨3591, 3595, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_5 :
    b6q1_03bba_evBoxOk 6 ⟨3595, 3599, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_6 :
    b6q1_03bba_evBoxOk 6 ⟨3599, 3603, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_7 :
    b6q1_03bba_evBoxOk 6 ⟨3603, 3607, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_8 :
    b6q1_03bba_evBoxOk 6 ⟨3607, 3615, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_9 :
    b6q1_03bba_evBoxOk 6 ⟨3615, 3623, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_10 :
    b6q1_03bba_evBoxOk 6 ⟨3623, 3631, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_11 :
    b6q1_03bba_evBoxOk 6 ⟨3631, 3639, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_12 :
    b6q1_03bba_evBoxOk 6 ⟨3639, 3647, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_13 :
    b6q1_03bba_evBoxOk 6 ⟨3647, 3655, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_14 :
    b6q1_03bba_evBoxOk 6 ⟨3655, 3663, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_15 :
    b6q1_03bba_evBoxOk 6 ⟨3663, 3679, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_16 :
    b6q1_03bba_evBoxOk 6 ⟨3679, 3695, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_17 :
    b6q1_03bba_evBoxOk 6 ⟨3695, 3711, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_18 :
    b6q1_03bba_evBoxOk 6 ⟨3711, 3727, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_19 :
    b6q1_03bba_evBoxOk 6 ⟨3727, 3743, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_20 :
    b6q1_03bba_evBoxOk 6 ⟨3743, 3759, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_21 :
    b6q1_03bba_evBoxOk 6 ⟨3759, 3775, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_22 :
    b6q1_03bba_evBoxOk 6 ⟨3775, 3791, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_23 :
    b6q1_03bba_evBoxOk 6 ⟨3791, 3807, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_24 :
    b6q1_03bba_evBoxOk 6 ⟨3807, 3823, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_25 :
    b6q1_03bba_evBoxOk 6 ⟨3823, 3839, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_26 :
    b6q1_03bba_evBoxOk 6 ⟨3839, 3855, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_27 :
    b6q1_03bba_evBoxOk 6 ⟨3855, 3871, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_28 :
    b6q1_03bba_evBoxOk 6 ⟨3871, 3887, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_29 :
    b6q1_03bba_evBoxOk 6 ⟨3887, 3903, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_30 :
    b6q1_03bba_evBoxOk 6 ⟨3903, 3919, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_31 :
    b6q1_03bba_evBoxOk 6 ⟨3919, 3935, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_32 :
    b6q1_03bba_evBoxOk 6 ⟨3935, 3951, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_33 :
    b6q1_03bba_evBoxOk 6 ⟨3951, 3967, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_34 :
    b6q1_03bba_evBoxOk 6 ⟨3967, 3983, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_35 :
    b6q1_03bba_evBoxOk 6 ⟨3983, 3999, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_36 :
    b6q1_03bba_evBoxOk 6 ⟨3999, 4015, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_37 :
    b6q1_03bba_evBoxOk 6 ⟨4015, 4031, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_38 :
    b6q1_03bba_evBoxOk 6 ⟨4031, 4047, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_39 :
    b6q1_03bba_evBoxOk 6 ⟨4047, 4063, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_40 :
    b6q1_03bba_evBoxOk 6 ⟨4063, 4079, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_41 :
    b6q1_03bba_evBoxOk 6 ⟨4079, 4095, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_42 :
    b6q1_03bba_evBoxOk 6 ⟨4095, 4111, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_43 :
    b6q1_03bba_evBoxOk 6 ⟨4111, 4127, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_44 :
    b6q1_03bba_evBoxOk 6 ⟨4127, 4143, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_45 :
    b6q1_03bba_evBoxOk 6 ⟨4143, 4159, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_46 :
    b6q1_03bba_evBoxOk 6 ⟨4159, 4175, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_47 :
    b6q1_03bba_evBoxOk 6 ⟨4175, 4191, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_48 :
    b6q1_03bba_evBoxOk 6 ⟨4191, 4207, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_49 :
    b6q1_03bba_evBoxOk 6 ⟨4207, 4223, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_50 :
    b6q1_03bba_evBoxOk 6 ⟨4223, 4239, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_51 :
    b6q1_03bba_evBoxOk 6 ⟨4239, 4255, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_52 :
    b6q1_03bba_evBoxOk 6 ⟨4255, 4271, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_53 :
    b6q1_03bba_evBoxOk 6 ⟨4271, 4279, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_54 :
    b6q1_03bba_evBoxOk 6 ⟨4279, 4287, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_55 :
    b6q1_03bba_evBoxOk 6 ⟨4287, 4295, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_56 :
    b6q1_03bba_evBoxOk 6 ⟨4295, 4303, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_57 :
    b6q1_03bba_evBoxOk 6 ⟨4303, 4311, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_58 :
    b6q1_03bba_evBoxOk 6 ⟨4311, 4319, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_59 :
    b6q1_03bba_evBoxOk 6 ⟨4319, 4327, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_60 :
    b6q1_03bba_evBoxOk 6 ⟨4327, 4335, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_61 :
    b6q1_03bba_evBoxOk 6 ⟨4335, 4343, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_62 :
    b6q1_03bba_evBoxOk 6 ⟨4343, 4351, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_63 :
    b6q1_03bba_evBoxOk 6 ⟨4351, 4359, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_64 :
    b6q1_03bba_evBoxOk 6 ⟨4359, 4367, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_65 :
    b6q1_03bba_evBoxOk 6 ⟨4367, 4375, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_66 :
    b6q1_03bba_evBoxOk 6 ⟨4375, 4383, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_67 :
    b6q1_03bba_evBoxOk 6 ⟨4383, 4391, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_68 :
    b6q1_03bba_evBoxOk 6 ⟨4391, 4399, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_69 :
    b6q1_03bba_evBoxOk 6 ⟨4399, 4407, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_70 :
    b6q1_03bba_evBoxOk 6 ⟨4407, 4415, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_71 :
    b6q1_03bba_evBoxOk 6 ⟨4415, 4423, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_72 :
    b6q1_03bba_evBoxOk 6 ⟨4423, 4431, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_73 :
    b6q1_03bba_evBoxOk 6 ⟨4431, 4439, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_74 :
    b6q1_03bba_evBoxOk 6 ⟨4439, 4447, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_75 :
    b6q1_03bba_evBoxOk 6 ⟨4447, 4455, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_76 :
    b6q1_03bba_evBoxOk 6 ⟨4455, 4463, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_77 :
    b6q1_03bba_evBoxOk 6 ⟨4463, 4479, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_78 :
    b6q1_03bba_evBoxOk 6 ⟨4479, 4495, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_79 :
    b6q1_03bba_evBoxOk 6 ⟨4495, 4511, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_80 :
    b6q1_03bba_evBoxOk 6 ⟨4511, 4527, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_81 :
    b6q1_03bba_evBoxOk 6 ⟨4527, 4543, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_82 :
    b6q1_03bba_evBoxOk 6 ⟨4543, 4559, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_83 :
    b6q1_03bba_evBoxOk 6 ⟨4559, 4575, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_84 :
    b6q1_03bba_evBoxOk 6 ⟨4575, 4591, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_85 :
    b6q1_03bba_evBoxOk 6 ⟨4591, 4607, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_86 :
    b6q1_03bba_evBoxOk 6 ⟨4607, 4623, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_87 :
    b6q1_03bba_evBoxOk 6 ⟨4623, 4639, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_88 :
    b6q1_03bba_evBoxOk 6 ⟨4639, 4655, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_89 :
    b6q1_03bba_evBoxOk 6 ⟨4655, 4671, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_90 :
    b6q1_03bba_evBoxOk 6 ⟨4671, 4687, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_91 :
    b6q1_03bba_evBoxOk 6 ⟨4687, 4703, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_92 :
    b6q1_03bba_evBoxOk 6 ⟨4703, 4719, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_93 :
    b6q1_03bba_evBoxOk 6 ⟨4719, 4735, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_94 :
    b6q1_03bba_evBoxOk 6 ⟨4735, 4751, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_95 :
    b6q1_03bba_evBoxOk 6 ⟨4751, 4767, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_96 :
    b6q1_03bba_evBoxOk 6 ⟨4767, 4783, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_97 :
    b6q1_03bba_evBoxOk 6 ⟨4783, 4799, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_98 :
    b6q1_03bba_evBoxOk 6 ⟨4799, 4815, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_99 :
    b6q1_03bba_evBoxOk 6 ⟨4815, 4831, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_100 :
    b6q1_03bba_evBoxOk 6 ⟨4831, 4847, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_101 :
    b6q1_03bba_evBoxOk 6 ⟨4847, 4863, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_102 :
    b6q1_03bba_evBoxOk 6 ⟨4863, 4879, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_103 :
    b6q1_03bba_evBoxOk 6 ⟨4879, 4895, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_104 :
    b6q1_03bba_evBoxOk 6 ⟨4895, 4911, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_105 :
    b6q1_03bba_evBoxOk 6 ⟨4911, 4927, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_106 :
    b6q1_03bba_evBoxOk 6 ⟨4927, 4943, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_107 :
    b6q1_03bba_evBoxOk 6 ⟨4943, 4959, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_108 :
    b6q1_03bba_evBoxOk 6 ⟨4959, 4975, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_109 :
    b6q1_03bba_evBoxOk 6 ⟨4975, 4991, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_110 :
    b6q1_03bba_evBoxOk 6 ⟨4991, 5007, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_111 :
    b6q1_03bba_evBoxOk 6 ⟨5007, 5023, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_112 :
    b6q1_03bba_evBoxOk 6 ⟨5023, 5039, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_113 :
    b6q1_03bba_evBoxOk 6 ⟨5039, 5055, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_114 :
    b6q1_03bba_evBoxOk 6 ⟨5055, 5071, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_115 :
    b6q1_03bba_evBoxOk 6 ⟨5071, 5087, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_116 :
    b6q1_03bba_evBoxOk 6 ⟨5087, 5103, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_117 :
    b6q1_03bba_evBoxOk 6 ⟨5103, 5119, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_118 :
    b6q1_03bba_evBoxOk 6 ⟨5119, 5135, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_119 :
    b6q1_03bba_evBoxOk 6 ⟨5135, 5151, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_120 :
    b6q1_03bba_evBoxOk 6 ⟨5151, 5167, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_121 :
    b6q1_03bba_evBoxOk 6 ⟨5167, 5175, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_122 :
    b6q1_03bba_evBoxOk 6 ⟨5175, 5183, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_123 :
    b6q1_03bba_evBoxOk 6 ⟨5183, 5191, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_124 :
    b6q1_03bba_evBoxOk 6 ⟨5191, 5199, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_125 :
    b6q1_03bba_evBoxOk 6 ⟨5199, 5207, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_126 :
    b6q1_03bba_evBoxOk 6 ⟨5207, 5215, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_127 :
    b6q1_03bba_evBoxOk 6 ⟨5215, 5223, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_128 :
    b6q1_03bba_evBoxOk 6 ⟨5223, 5231, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_129 :
    b6q1_03bba_evBoxOk 6 ⟨5231, 5239, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_130 :
    b6q1_03bba_evBoxOk 6 ⟨5239, 5247, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_131 :
    b6q1_03bba_evBoxOk 6 ⟨5247, 5255, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_132 :
    b6q1_03bba_evBoxOk 6 ⟨5255, 5263, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_133 :
    b6q1_03bba_evBoxOk 6 ⟨5263, 5271, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_134 :
    b6q1_03bba_evBoxOk 6 ⟨5271, 5279, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_135 :
    b6q1_03bba_evBoxOk 6 ⟨5279, 5283, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_136 :
    b6q1_03bba_evBoxOk 6 ⟨5283, 5287, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_137 :
    b6q1_03bba_evBoxOk 6 ⟨5287, 5291, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_138 :
    b6q1_03bba_evBoxOk 6 ⟨5291, 5295, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_139 :
    b6q1_03bba_evBoxOk 6 ⟨5295, 5299, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_140 :
    b6q1_03bba_evBoxOk 6 ⟨5299, 5303, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_141 :
    b6q1_03bba_evBoxOk 6 ⟨5303, 5307, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_142 :
    b6q1_03bba_evBoxOk 6 ⟨5307, 5311, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_143 :
    b6q1_03bba_evBoxOk 6 ⟨5311, 5315, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_144 :
    b6q1_03bba_evBoxOk 6 ⟨5315, 5319, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_145 :
    b6q1_03bba_evBoxOk 6 ⟨5319, 5323, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_146 :
    b6q1_03bba_evBoxOk 6 ⟨5323, 5327, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_147 :
    b6q1_03bba_evBoxOk 6 ⟨5327, 5331, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_148 :
    b6q1_03bba_evBoxOk 6 ⟨5331, 5335, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_149 :
    b6q1_03bba_evBoxOk 6 ⟨5335, 5339, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_150 :
    b6q1_03bba_evBoxOk 6 ⟨5339, 5343, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_151 :
    b6q1_03bba_evBoxOk 6 ⟨5343, 5347, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_152 :
    b6q1_03bba_evBoxOk 6 ⟨5347, 5351, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_153 :
    b6q1_03bba_evBoxOk 6 ⟨5351, 5359, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_154 :
    b6q1_03bba_evBoxOk 6 ⟨5359, 5367, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_155 :
    b6q1_03bba_evBoxOk 6 ⟨5367, 5375, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_156 :
    b6q1_03bba_evBoxOk 6 ⟨5375, 5383, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_157 :
    b6q1_03bba_evBoxOk 6 ⟨5383, 5391, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_158 :
    b6q1_03bba_evBoxOk 6 ⟨5391, 5399, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_159 :
    b6q1_03bba_evBoxOk 6 ⟨5399, 5407, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_160 :
    b6q1_03bba_evBoxOk 6 ⟨5407, 5415, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_161 :
    b6q1_03bba_evBoxOk 6 ⟨5415, 5423, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_162 :
    b6q1_03bba_evBoxOk 6 ⟨5423, 5431, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_163 :
    b6q1_03bba_evBoxOk 6 ⟨5431, 5439, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_164 :
    b6q1_03bba_evBoxOk 6 ⟨5439, 5447, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_165 :
    b6q1_03bba_evBoxOk 6 ⟨5447, 5455, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_166 :
    b6q1_03bba_evBoxOk 6 ⟨5455, 5463, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_167 :
    b6q1_03bba_evBoxOk 6 ⟨5463, 5471, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_168 :
    b6q1_03bba_evBoxOk 6 ⟨5471, 5487, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_169 :
    b6q1_03bba_evBoxOk 6 ⟨5487, 5503, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_170 :
    b6q1_03bba_evBoxOk 6 ⟨5503, 5519, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_171 :
    b6q1_03bba_evBoxOk 6 ⟨5519, 5535, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_172 :
    b6q1_03bba_evBoxOk 6 ⟨5535, 5551, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_173 :
    b6q1_03bba_evBoxOk 6 ⟨5551, 5567, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_174 :
    b6q1_03bba_evBoxOk 6 ⟨5567, 5583, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_175 :
    b6q1_03bba_evBoxOk 6 ⟨5583, 5599, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_176 :
    b6q1_03bba_evBoxOk 6 ⟨5599, 5615, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_177 :
    b6q1_03bba_evBoxOk 6 ⟨5615, 5631, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_178 :
    b6q1_03bba_evBoxOk 6 ⟨5631, 5647, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_179 :
    b6q1_03bba_evBoxOk 6 ⟨5647, 5663, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_180 :
    b6q1_03bba_evBoxOk 6 ⟨5663, 5679, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_181 :
    b6q1_03bba_evBoxOk 6 ⟨5679, 5695, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_182 :
    b6q1_03bba_evBoxOk 6 ⟨5695, 5711, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_183 :
    b6q1_03bba_evBoxOk 6 ⟨5711, 5727, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_184 :
    b6q1_03bba_evBoxOk 6 ⟨5727, 5743, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_185 :
    b6q1_03bba_evBoxOk 6 ⟨5743, 5759, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_186 :
    b6q1_03bba_evBoxOk 6 ⟨5759, 5775, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_187 :
    b6q1_03bba_evBoxOk 6 ⟨5775, 5791, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_188 :
    b6q1_03bba_evBoxOk 6 ⟨5791, 5823, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_189 :
    b6q1_03bba_evBoxOk 6 ⟨5823, 5855, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_190 :
    b6q1_03bba_evBoxOk 6 ⟨5855, 5887, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_191 :
    b6q1_03bba_evBoxOk 6 ⟨5887, 5919, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_192 :
    b6q1_03bba_evBoxOk 6 ⟨5919, 5951, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_193 :
    b6q1_03bba_evBoxOk 6 ⟨5951, 5983, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_194 :
    b6q1_03bba_evBoxOk 6 ⟨5983, 6015, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_195 :
    b6q1_03bba_evBoxOk 6 ⟨6015, 6047, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_196 :
    b6q1_03bba_evBoxOk 6 ⟨6047, 6079, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_197 :
    b6q1_03bba_evBoxOk 6 ⟨6079, 6111, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_198 :
    b6q1_03bba_evBoxOk 6 ⟨6111, 6143, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_199 :
    b6q1_03bba_evBoxOk 6 ⟨6143, 6175, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_200 :
    b6q1_03bba_evBoxOk 6 ⟨6175, 6207, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_201 :
    b6q1_03bba_evBoxOk 6 ⟨6207, 6239, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_202 :
    b6q1_03bba_evBoxOk 6 ⟨6239, 6271, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_203 :
    b6q1_03bba_evBoxOk 6 ⟨6271, 6303, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_204 :
    b6q1_03bba_evBoxOk 6 ⟨6303, 6335, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_205 :
    b6q1_03bba_evBoxOk 6 ⟨6335, 6367, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_206 :
    b6q1_03bba_evBoxOk 6 ⟨6367, 6399, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_207 :
    b6q1_03bba_evBoxOk 6 ⟨6399, 6431, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_208 :
    b6q1_03bba_evBoxOk 6 ⟨6431, 6463, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_209 :
    b6q1_03bba_evBoxOk 6 ⟨6463, 6495, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_210 :
    b6q1_03bba_evBoxOk 6 ⟨6495, 6527, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_211 :
    b6q1_03bba_evBoxOk 6 ⟨6527, 6559, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_212 :
    b6q1_03bba_evBoxOk 6 ⟨6559, 6591, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_213 :
    b6q1_03bba_evBoxOk 6 ⟨6591, 6655, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_214 :
    b6q1_03bba_evBoxOk 6 ⟨6655, 6719, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_215 :
    b6q1_03bba_evBoxOk 6 ⟨6719, 6783, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_216 :
    b6q1_03bba_evBoxOk 6 ⟨6783, 6847, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_217 :
    b6q1_03bba_evBoxOk 6 ⟨6847, 6911, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_218 :
    b6q1_03bba_evBoxOk 6 ⟨6911, 6975, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_219 :
    b6q1_03bba_evBoxOk 6 ⟨6975, 7039, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_220 :
    b6q1_03bba_evBoxOk 6 ⟨7039, 7103, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_221 :
    b6q1_03bba_evBoxOk 6 ⟨7103, 7167, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_222 :
    b6q1_03bba_evBoxOk 6 ⟨7167, 7231, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_223 :
    b6q1_03bba_evBoxOk 6 ⟨7231, 7295, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_224 :
    b6q1_03bba_evBoxOk 6 ⟨7295, 7359, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_225 :
    b6q1_03bba_evBoxOk 6 ⟨7359, 7423, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_226 :
    b6q1_03bba_evBoxOk 6 ⟨7423, 7487, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_227 :
    b6q1_03bba_evBoxOk 6 ⟨7487, 7551, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_228 :
    b6q1_03bba_evBoxOk 6 ⟨7551, 7615, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_229 :
    b6q1_03bba_evBoxOk 6 ⟨7615, 7679, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_230 :
    b6q1_03bba_evBoxOk 6 ⟨7679, 7743, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_231 :
    b6q1_03bba_evBoxOk 6 ⟨7743, 7807, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_232 :
    b6q1_03bba_evBoxOk 6 ⟨7807, 7871, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_233 :
    b6q1_03bba_evBoxOk 6 ⟨7871, 7935, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_234 :
    b6q1_03bba_evBoxOk 6 ⟨7935, 8063, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_235 :
    b6q1_03bba_evBoxOk 6 ⟨8063, 8191, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_236 :
    b6q1_03bba_evBoxOk 6 ⟨8191, 8319, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_237 :
    b6q1_03bba_evBoxOk 6 ⟨8319, 8447, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_238 :
    b6q1_03bba_evBoxOk 6 ⟨8447, 8575, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_239 :
    b6q1_03bba_evBoxOk 6 ⟨8575, 8703, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_240 :
    b6q1_03bba_evBoxOk 6 ⟨8703, 8831, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_241 :
    b6q1_03bba_evBoxOk 6 ⟨8831, 8959, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_242 :
    b6q1_03bba_evBoxOk 6 ⟨8959, 9087, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_243 :
    b6q1_03bba_evBoxOk 6 ⟨9087, 9215, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_244 :
    b6q1_03bba_evBoxOk 6 ⟨9215, 9343, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_245 :
    b6q1_03bba_evBoxOk 6 ⟨9343, 9471, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_246 :
    b6q1_03bba_evBoxOk 6 ⟨9471, 9599, 512, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_247 :
    b6q1_03bba_evBoxOk 6 ⟨9599, 9727, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_248 :
    b6q1_03bba_evBoxOk 6 ⟨9727, 9855, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_249 :
    b6q1_03bba_evBoxOk 6 ⟨9855, 9983, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_250 :
    b6q1_03bba_evBoxOk 6 ⟨9983, 10111, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_251 :
    b6q1_03bba_evBoxOk 6 ⟨10111, 10367, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_252 :
    b6q1_03bba_evBoxOk 6 ⟨10367, 10623, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_253 :
    b6q1_03bba_evBoxOk 6 ⟨10623, 10879, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_254 :
    b6q1_03bba_evBoxOk 6 ⟨10879, 11135, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_255 :
    b6q1_03bba_evBoxOk 6 ⟨11135, 11391, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_256 :
    b6q1_03bba_evBoxOk 6 ⟨11391, 11647, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_257 :
    b6q1_03bba_evBoxOk 6 ⟨11647, 11903, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_258 :
    b6q1_03bba_evBoxOk 6 ⟨11903, 12159, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_259 :
    b6q1_03bba_evBoxOk 6 ⟨12159, 12415, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_260 :
    b6q1_03bba_evBoxOk 6 ⟨12415, 12671, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_261 :
    b6q1_03bba_evBoxOk 6 ⟨12671, 12927, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_262 :
    b6q1_03bba_evBoxOk 6 ⟨12927, 13183, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_263 :
    b6q1_03bba_evBoxOk 6 ⟨13183, 13439, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_264 :
    b6q1_03bba_evBoxOk 6 ⟨13439, 13695, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_265 :
    b6q1_03bba_evBoxOk 6 ⟨13695, 13951, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_266 :
    b6q1_03bba_evBoxOk 6 ⟨13951, 14207, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_267 :
    b6q1_03bba_evBoxOk 6 ⟨14207, 14463, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_268 :
    b6q1_03bba_evBoxOk 6 ⟨14463, 14975, 512, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_269 :
    b6q1_03bba_evBoxOk 6 ⟨14975, 15487, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_270 :
    b6q1_03bba_evBoxOk 6 ⟨15487, 15999, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_271 :
    b6q1_03bba_evBoxOk 6 ⟨15999, 16511, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_272 :
    b6q1_03bba_evBoxOk 6 ⟨16511, 17023, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_273 :
    b6q1_03bba_evBoxOk 6 ⟨17023, 17535, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_274 :
    b6q1_03bba_evBoxOk 6 ⟨17535, 18047, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_275 :
    b6q1_03bba_evBoxOk 6 ⟨18047, 18559, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_276 :
    b6q1_03bba_evBoxOk 6 ⟨18559, 19071, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_277 :
    b6q1_03bba_evBoxOk 6 ⟨19071, 19583, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_278 :
    b6q1_03bba_evBoxOk 6 ⟨19583, 20095, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_279 :
    b6q1_03bba_evBoxOk 6 ⟨20095, 20607, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_280 :
    b6q1_03bba_evBoxOk 6 ⟨20607, 21119, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_281 :
    b6q1_03bba_evBoxOk 6 ⟨21119, 21631, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_282 :
    b6q1_03bba_evBoxOk 6 ⟨21631, 22143, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_283 :
    b6q1_03bba_evBoxOk 6 ⟨22143, 22655, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_284 :
    b6q1_03bba_evBoxOk 6 ⟨22655, 23167, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_285 :
    b6q1_03bba_evBoxOk 6 ⟨23167, 23679, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_286 :
    b6q1_03bba_evBoxOk 6 ⟨23679, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
      b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
      b6q1_03bba_hsI b6q1_03bba_hσI b6q1_03bba_heI
      6 48 1
      4327 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
      b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
      b6q1_03bba_hsI b6q1_03bba_hσI b6q1_03bba_heI
      6 48 1
      7 1 (b6q1_03bba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_59 <|
  hr
private theorem b6q1_03bba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
      b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
      b6q1_03bba_hsI b6q1_03bba_hσI b6q1_03bba_heI
      6 48 1
      5151 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
      b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
      b6q1_03bba_hsI b6q1_03bba_hσI b6q1_03bba_heI
      6 48 1
      4327 512 (b6q1_03bba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_119 <|
  hr
private theorem b6q1_03bba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
      b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
      b6q1_03bba_hsI b6q1_03bba_hσI b6q1_03bba_heI
      6 48 1
      5663 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
      b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
      b6q1_03bba_hsI b6q1_03bba_hσI b6q1_03bba_heI
      6 48 1
      5151 512 (b6q1_03bba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_179 <|
  hr
private theorem b6q1_03bba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
      b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
      b6q1_03bba_hsI b6q1_03bba_hσI b6q1_03bba_heI
      6 48 1
      8703 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
      b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
      b6q1_03bba_hsI b6q1_03bba_hσI b6q1_03bba_heI
      6 48 1
      5663 512 (b6q1_03bba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_239 <|
  hr
private theorem b6q1_03bba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
      b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
      b6q1_03bba_hsI b6q1_03bba_hσI b6q1_03bba_heI
      6 48 1
      8703 512 b6q1_03bba_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bba_ev6_286 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6q1_03bba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
      b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
      b6q1_03bba_hsI b6q1_03bba_hσI b6q1_03bba_heI
      6 48 1
      7 1 b6q1_03bba_ev6_boxes = true :=
  b6q1_03bba_ev6_ok_s0 <|
  b6q1_03bba_ev6_ok_s1 <|
  b6q1_03bba_ev6_ok_s2 <|
  b6q1_03bba_ev6_ok_s3 <|
  b6q1_03bba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
