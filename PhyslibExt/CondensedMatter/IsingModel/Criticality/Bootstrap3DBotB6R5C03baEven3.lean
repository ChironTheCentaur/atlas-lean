/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03baCore

/-!
# Mixed Even Chunk 3 for `[0.517525,0.517613]x[1.3992,1.3994]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r5c_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_03ba_ev6_0 :
    b6r5c_03ba_evBoxOk 6 ⟨3584, 3585, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_1 :
    b6r5c_03ba_evBoxOk 6 ⟨3585, 3587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_2 :
    b6r5c_03ba_evBoxOk 6 ⟨3587, 3591, 512, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_3 :
    b6r5c_03ba_evBoxOk 6 ⟨3591, 3593, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_4 :
    b6r5c_03ba_evBoxOk 6 ⟨3593, 3595, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_5 :
    b6r5c_03ba_evBoxOk 6 ⟨3595, 3597, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_6 :
    b6r5c_03ba_evBoxOk 6 ⟨3597, 3598, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_7 :
    b6r5c_03ba_evBoxOk 6 ⟨3598, 3599, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_8 :
    b6r5c_03ba_evBoxOk 6 ⟨3599, 3600, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_9 :
    b6r5c_03ba_evBoxOk 6 ⟨3600, 3601, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_10 :
    b6r5c_03ba_evBoxOk 6 ⟨3601, 3603, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_11 :
    b6r5c_03ba_evBoxOk 6 ⟨3603, 3605, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_12 :
    b6r5c_03ba_evBoxOk 6 ⟨3605, 3607, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_13 :
    b6r5c_03ba_evBoxOk 6 ⟨3607, 3611, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_14 :
    b6r5c_03ba_evBoxOk 6 ⟨3611, 3615, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_15 :
    b6r5c_03ba_evBoxOk 6 ⟨3615, 3619, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_16 :
    b6r5c_03ba_evBoxOk 6 ⟨3619, 3623, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_17 :
    b6r5c_03ba_evBoxOk 6 ⟨3623, 3631, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_18 :
    b6r5c_03ba_evBoxOk 6 ⟨3631, 3639, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_19 :
    b6r5c_03ba_evBoxOk 6 ⟨3639, 3647, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_20 :
    b6r5c_03ba_evBoxOk 6 ⟨3647, 3655, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_21 :
    b6r5c_03ba_evBoxOk 6 ⟨3655, 3663, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_22 :
    b6r5c_03ba_evBoxOk 6 ⟨3663, 3671, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_23 :
    b6r5c_03ba_evBoxOk 6 ⟨3671, 3679, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_24 :
    b6r5c_03ba_evBoxOk 6 ⟨3679, 3695, 512, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_25 :
    b6r5c_03ba_evBoxOk 6 ⟨3695, 3711, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_26 :
    b6r5c_03ba_evBoxOk 6 ⟨3711, 3727, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_27 :
    b6r5c_03ba_evBoxOk 6 ⟨3727, 3743, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_28 :
    b6r5c_03ba_evBoxOk 6 ⟨3743, 3759, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_29 :
    b6r5c_03ba_evBoxOk 6 ⟨3759, 3775, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_30 :
    b6r5c_03ba_evBoxOk 6 ⟨3775, 3791, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_31 :
    b6r5c_03ba_evBoxOk 6 ⟨3791, 3807, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_32 :
    b6r5c_03ba_evBoxOk 6 ⟨3807, 3823, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_33 :
    b6r5c_03ba_evBoxOk 6 ⟨3823, 3839, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_34 :
    b6r5c_03ba_evBoxOk 6 ⟨3839, 3855, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_35 :
    b6r5c_03ba_evBoxOk 6 ⟨3855, 3871, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_36 :
    b6r5c_03ba_evBoxOk 6 ⟨3871, 3887, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_37 :
    b6r5c_03ba_evBoxOk 6 ⟨3887, 3903, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_38 :
    b6r5c_03ba_evBoxOk 6 ⟨3903, 3919, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_39 :
    b6r5c_03ba_evBoxOk 6 ⟨3919, 3935, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_40 :
    b6r5c_03ba_evBoxOk 6 ⟨3935, 3951, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_41 :
    b6r5c_03ba_evBoxOk 6 ⟨3951, 3967, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_42 :
    b6r5c_03ba_evBoxOk 6 ⟨3967, 3983, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_43 :
    b6r5c_03ba_evBoxOk 6 ⟨3983, 3999, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_44 :
    b6r5c_03ba_evBoxOk 6 ⟨3999, 4015, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_45 :
    b6r5c_03ba_evBoxOk 6 ⟨4015, 4031, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_46 :
    b6r5c_03ba_evBoxOk 6 ⟨4031, 4047, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_47 :
    b6r5c_03ba_evBoxOk 6 ⟨4047, 4063, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_48 :
    b6r5c_03ba_evBoxOk 6 ⟨4063, 4079, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_49 :
    b6r5c_03ba_evBoxOk 6 ⟨4079, 4095, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_50 :
    b6r5c_03ba_evBoxOk 6 ⟨4095, 4111, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_51 :
    b6r5c_03ba_evBoxOk 6 ⟨4111, 4127, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_52 :
    b6r5c_03ba_evBoxOk 6 ⟨4127, 4143, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_53 :
    b6r5c_03ba_evBoxOk 6 ⟨4143, 4159, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_54 :
    b6r5c_03ba_evBoxOk 6 ⟨4159, 4175, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_55 :
    b6r5c_03ba_evBoxOk 6 ⟨4175, 4191, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_56 :
    b6r5c_03ba_evBoxOk 6 ⟨4191, 4207, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_57 :
    b6r5c_03ba_evBoxOk 6 ⟨4207, 4223, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_58 :
    b6r5c_03ba_evBoxOk 6 ⟨4223, 4239, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_59 :
    b6r5c_03ba_evBoxOk 6 ⟨4239, 4247, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_60 :
    b6r5c_03ba_evBoxOk 6 ⟨4247, 4255, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_61 :
    b6r5c_03ba_evBoxOk 6 ⟨4255, 4263, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_62 :
    b6r5c_03ba_evBoxOk 6 ⟨4263, 4271, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_63 :
    b6r5c_03ba_evBoxOk 6 ⟨4271, 4279, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_64 :
    b6r5c_03ba_evBoxOk 6 ⟨4279, 4287, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_65 :
    b6r5c_03ba_evBoxOk 6 ⟨4287, 4295, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_66 :
    b6r5c_03ba_evBoxOk 6 ⟨4295, 4303, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_67 :
    b6r5c_03ba_evBoxOk 6 ⟨4303, 4311, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_68 :
    b6r5c_03ba_evBoxOk 6 ⟨4311, 4319, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_69 :
    b6r5c_03ba_evBoxOk 6 ⟨4319, 4327, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_70 :
    b6r5c_03ba_evBoxOk 6 ⟨4327, 4335, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_71 :
    b6r5c_03ba_evBoxOk 6 ⟨4335, 4343, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_72 :
    b6r5c_03ba_evBoxOk 6 ⟨4343, 4351, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_73 :
    b6r5c_03ba_evBoxOk 6 ⟨4351, 4359, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_74 :
    b6r5c_03ba_evBoxOk 6 ⟨4359, 4367, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_75 :
    b6r5c_03ba_evBoxOk 6 ⟨4367, 4371, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_76 :
    b6r5c_03ba_evBoxOk 6 ⟨4371, 4375, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_77 :
    b6r5c_03ba_evBoxOk 6 ⟨4375, 4379, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_78 :
    b6r5c_03ba_evBoxOk 6 ⟨4379, 4383, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_79 :
    b6r5c_03ba_evBoxOk 6 ⟨4383, 4387, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_80 :
    b6r5c_03ba_evBoxOk 6 ⟨4387, 4391, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_81 :
    b6r5c_03ba_evBoxOk 6 ⟨4391, 4395, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_82 :
    b6r5c_03ba_evBoxOk 6 ⟨4395, 4399, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_83 :
    b6r5c_03ba_evBoxOk 6 ⟨4399, 4403, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_84 :
    b6r5c_03ba_evBoxOk 6 ⟨4403, 4407, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_85 :
    b6r5c_03ba_evBoxOk 6 ⟨4407, 4411, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_86 :
    b6r5c_03ba_evBoxOk 6 ⟨4411, 4415, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_87 :
    b6r5c_03ba_evBoxOk 6 ⟨4415, 4419, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_88 :
    b6r5c_03ba_evBoxOk 6 ⟨4419, 4423, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_89 :
    b6r5c_03ba_evBoxOk 6 ⟨4423, 4427, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_90 :
    b6r5c_03ba_evBoxOk 6 ⟨4427, 4431, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_91 :
    b6r5c_03ba_evBoxOk 6 ⟨4431, 4435, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_92 :
    b6r5c_03ba_evBoxOk 6 ⟨4435, 4439, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_93 :
    b6r5c_03ba_evBoxOk 6 ⟨4439, 4443, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_94 :
    b6r5c_03ba_evBoxOk 6 ⟨4443, 4447, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_95 :
    b6r5c_03ba_evBoxOk 6 ⟨4447, 4451, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_96 :
    b6r5c_03ba_evBoxOk 6 ⟨4451, 4455, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_97 :
    b6r5c_03ba_evBoxOk 6 ⟨4455, 4459, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_98 :
    b6r5c_03ba_evBoxOk 6 ⟨4459, 4463, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_99 :
    b6r5c_03ba_evBoxOk 6 ⟨4463, 4467, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_100 :
    b6r5c_03ba_evBoxOk 6 ⟨4467, 4475, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_101 :
    b6r5c_03ba_evBoxOk 6 ⟨4475, 4483, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_102 :
    b6r5c_03ba_evBoxOk 6 ⟨4483, 4491, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_103 :
    b6r5c_03ba_evBoxOk 6 ⟨4491, 4499, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_104 :
    b6r5c_03ba_evBoxOk 6 ⟨4499, 4507, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_105 :
    b6r5c_03ba_evBoxOk 6 ⟨4507, 4515, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_106 :
    b6r5c_03ba_evBoxOk 6 ⟨4515, 4523, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_107 :
    b6r5c_03ba_evBoxOk 6 ⟨4523, 4531, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_108 :
    b6r5c_03ba_evBoxOk 6 ⟨4531, 4539, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_109 :
    b6r5c_03ba_evBoxOk 6 ⟨4539, 4547, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_110 :
    b6r5c_03ba_evBoxOk 6 ⟨4547, 4555, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_111 :
    b6r5c_03ba_evBoxOk 6 ⟨4555, 4563, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_112 :
    b6r5c_03ba_evBoxOk 6 ⟨4563, 4571, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_113 :
    b6r5c_03ba_evBoxOk 6 ⟨4571, 4587, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_114 :
    b6r5c_03ba_evBoxOk 6 ⟨4587, 4603, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_115 :
    b6r5c_03ba_evBoxOk 6 ⟨4603, 4619, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_116 :
    b6r5c_03ba_evBoxOk 6 ⟨4619, 4635, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_117 :
    b6r5c_03ba_evBoxOk 6 ⟨4635, 4651, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_118 :
    b6r5c_03ba_evBoxOk 6 ⟨4651, 4667, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_119 :
    b6r5c_03ba_evBoxOk 6 ⟨4667, 4683, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_120 :
    b6r5c_03ba_evBoxOk 6 ⟨4683, 4699, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_121 :
    b6r5c_03ba_evBoxOk 6 ⟨4699, 4715, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_122 :
    b6r5c_03ba_evBoxOk 6 ⟨4715, 4731, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_123 :
    b6r5c_03ba_evBoxOk 6 ⟨4731, 4747, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_124 :
    b6r5c_03ba_evBoxOk 6 ⟨4747, 4763, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_125 :
    b6r5c_03ba_evBoxOk 6 ⟨4763, 4779, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_126 :
    b6r5c_03ba_evBoxOk 6 ⟨4779, 4795, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_127 :
    b6r5c_03ba_evBoxOk 6 ⟨4795, 4811, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_128 :
    b6r5c_03ba_evBoxOk 6 ⟨4811, 4827, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_129 :
    b6r5c_03ba_evBoxOk 6 ⟨4827, 4843, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_130 :
    b6r5c_03ba_evBoxOk 6 ⟨4843, 4859, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_131 :
    b6r5c_03ba_evBoxOk 6 ⟨4859, 4875, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_132 :
    b6r5c_03ba_evBoxOk 6 ⟨4875, 4891, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_133 :
    b6r5c_03ba_evBoxOk 6 ⟨4891, 4907, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_134 :
    b6r5c_03ba_evBoxOk 6 ⟨4907, 4923, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_135 :
    b6r5c_03ba_evBoxOk 6 ⟨4923, 4939, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_136 :
    b6r5c_03ba_evBoxOk 6 ⟨4939, 4955, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_137 :
    b6r5c_03ba_evBoxOk 6 ⟨4955, 4971, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_138 :
    b6r5c_03ba_evBoxOk 6 ⟨4971, 4987, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_139 :
    b6r5c_03ba_evBoxOk 6 ⟨4987, 5003, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_140 :
    b6r5c_03ba_evBoxOk 6 ⟨5003, 5019, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_141 :
    b6r5c_03ba_evBoxOk 6 ⟨5019, 5035, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_142 :
    b6r5c_03ba_evBoxOk 6 ⟨5035, 5051, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_143 :
    b6r5c_03ba_evBoxOk 6 ⟨5051, 5067, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_144 :
    b6r5c_03ba_evBoxOk 6 ⟨5067, 5075, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_145 :
    b6r5c_03ba_evBoxOk 6 ⟨5075, 5083, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_146 :
    b6r5c_03ba_evBoxOk 6 ⟨5083, 5091, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_147 :
    b6r5c_03ba_evBoxOk 6 ⟨5091, 5099, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_148 :
    b6r5c_03ba_evBoxOk 6 ⟨5099, 5107, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_149 :
    b6r5c_03ba_evBoxOk 6 ⟨5107, 5115, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_150 :
    b6r5c_03ba_evBoxOk 6 ⟨5115, 5123, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_151 :
    b6r5c_03ba_evBoxOk 6 ⟨5123, 5131, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_152 :
    b6r5c_03ba_evBoxOk 6 ⟨5131, 5139, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_153 :
    b6r5c_03ba_evBoxOk 6 ⟨5139, 5147, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_154 :
    b6r5c_03ba_evBoxOk 6 ⟨5147, 5155, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_155 :
    b6r5c_03ba_evBoxOk 6 ⟨5155, 5163, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_156 :
    b6r5c_03ba_evBoxOk 6 ⟨5163, 5171, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_157 :
    b6r5c_03ba_evBoxOk 6 ⟨5171, 5179, 512, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_158 :
    b6r5c_03ba_evBoxOk 6 ⟨5179, 5183, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_159 :
    b6r5c_03ba_evBoxOk 6 ⟨5183, 5187, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_160 :
    b6r5c_03ba_evBoxOk 6 ⟨5187, 5191, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_161 :
    b6r5c_03ba_evBoxOk 6 ⟨5191, 5195, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_162 :
    b6r5c_03ba_evBoxOk 6 ⟨5195, 5199, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_163 :
    b6r5c_03ba_evBoxOk 6 ⟨5199, 5203, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_164 :
    b6r5c_03ba_evBoxOk 6 ⟨5203, 5207, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_165 :
    b6r5c_03ba_evBoxOk 6 ⟨5207, 5211, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_166 :
    b6r5c_03ba_evBoxOk 6 ⟨5211, 5215, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_167 :
    b6r5c_03ba_evBoxOk 6 ⟨5215, 5219, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_168 :
    b6r5c_03ba_evBoxOk 6 ⟨5219, 5223, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_169 :
    b6r5c_03ba_evBoxOk 6 ⟨5223, 5227, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_170 :
    b6r5c_03ba_evBoxOk 6 ⟨5227, 5231, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_171 :
    b6r5c_03ba_evBoxOk 6 ⟨5231, 5235, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_172 :
    b6r5c_03ba_evBoxOk 6 ⟨5235, 5239, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_173 :
    b6r5c_03ba_evBoxOk 6 ⟨5239, 5243, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_174 :
    b6r5c_03ba_evBoxOk 6 ⟨5243, 5247, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_175 :
    b6r5c_03ba_evBoxOk 6 ⟨5247, 5251, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_176 :
    b6r5c_03ba_evBoxOk 6 ⟨5251, 5255, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_177 :
    b6r5c_03ba_evBoxOk 6 ⟨5255, 5259, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_178 :
    b6r5c_03ba_evBoxOk 6 ⟨5259, 5263, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_179 :
    b6r5c_03ba_evBoxOk 6 ⟨5263, 5267, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_180 :
    b6r5c_03ba_evBoxOk 6 ⟨5267, 5271, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_181 :
    b6r5c_03ba_evBoxOk 6 ⟨5271, 5275, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_182 :
    b6r5c_03ba_evBoxOk 6 ⟨5275, 5283, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_183 :
    b6r5c_03ba_evBoxOk 6 ⟨5283, 5291, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_184 :
    b6r5c_03ba_evBoxOk 6 ⟨5291, 5299, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_185 :
    b6r5c_03ba_evBoxOk 6 ⟨5299, 5307, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_186 :
    b6r5c_03ba_evBoxOk 6 ⟨5307, 5315, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_187 :
    b6r5c_03ba_evBoxOk 6 ⟨5315, 5323, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_188 :
    b6r5c_03ba_evBoxOk 6 ⟨5323, 5331, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_189 :
    b6r5c_03ba_evBoxOk 6 ⟨5331, 5339, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_190 :
    b6r5c_03ba_evBoxOk 6 ⟨5339, 5347, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_191 :
    b6r5c_03ba_evBoxOk 6 ⟨5347, 5355, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_192 :
    b6r5c_03ba_evBoxOk 6 ⟨5355, 5363, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_193 :
    b6r5c_03ba_evBoxOk 6 ⟨5363, 5371, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_194 :
    b6r5c_03ba_evBoxOk 6 ⟨5371, 5379, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_195 :
    b6r5c_03ba_evBoxOk 6 ⟨5379, 5395, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_196 :
    b6r5c_03ba_evBoxOk 6 ⟨5395, 5411, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_197 :
    b6r5c_03ba_evBoxOk 6 ⟨5411, 5427, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_198 :
    b6r5c_03ba_evBoxOk 6 ⟨5427, 5443, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_199 :
    b6r5c_03ba_evBoxOk 6 ⟨5443, 5459, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_200 :
    b6r5c_03ba_evBoxOk 6 ⟨5459, 5475, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_201 :
    b6r5c_03ba_evBoxOk 6 ⟨5475, 5491, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_202 :
    b6r5c_03ba_evBoxOk 6 ⟨5491, 5507, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_203 :
    b6r5c_03ba_evBoxOk 6 ⟨5507, 5523, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_204 :
    b6r5c_03ba_evBoxOk 6 ⟨5523, 5539, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_205 :
    b6r5c_03ba_evBoxOk 6 ⟨5539, 5555, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_206 :
    b6r5c_03ba_evBoxOk 6 ⟨5555, 5571, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_207 :
    b6r5c_03ba_evBoxOk 6 ⟨5571, 5587, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_208 :
    b6r5c_03ba_evBoxOk 6 ⟨5587, 5603, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_209 :
    b6r5c_03ba_evBoxOk 6 ⟨5603, 5619, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_210 :
    b6r5c_03ba_evBoxOk 6 ⟨5619, 5635, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_211 :
    b6r5c_03ba_evBoxOk 6 ⟨5635, 5651, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_212 :
    b6r5c_03ba_evBoxOk 6 ⟨5651, 5683, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_213 :
    b6r5c_03ba_evBoxOk 6 ⟨5683, 5715, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_214 :
    b6r5c_03ba_evBoxOk 6 ⟨5715, 5747, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_215 :
    b6r5c_03ba_evBoxOk 6 ⟨5747, 5779, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_216 :
    b6r5c_03ba_evBoxOk 6 ⟨5779, 5811, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_217 :
    b6r5c_03ba_evBoxOk 6 ⟨5811, 5843, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_218 :
    b6r5c_03ba_evBoxOk 6 ⟨5843, 5875, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_219 :
    b6r5c_03ba_evBoxOk 6 ⟨5875, 5907, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_220 :
    b6r5c_03ba_evBoxOk 6 ⟨5907, 5939, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_221 :
    b6r5c_03ba_evBoxOk 6 ⟨5939, 5971, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_222 :
    b6r5c_03ba_evBoxOk 6 ⟨5971, 6003, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_223 :
    b6r5c_03ba_evBoxOk 6 ⟨6003, 6035, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_224 :
    b6r5c_03ba_evBoxOk 6 ⟨6035, 6067, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_225 :
    b6r5c_03ba_evBoxOk 6 ⟨6067, 6099, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_226 :
    b6r5c_03ba_evBoxOk 6 ⟨6099, 6131, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_227 :
    b6r5c_03ba_evBoxOk 6 ⟨6131, 6163, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_228 :
    b6r5c_03ba_evBoxOk 6 ⟨6163, 6195, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_229 :
    b6r5c_03ba_evBoxOk 6 ⟨6195, 6227, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_230 :
    b6r5c_03ba_evBoxOk 6 ⟨6227, 6259, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_231 :
    b6r5c_03ba_evBoxOk 6 ⟨6259, 6291, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_232 :
    b6r5c_03ba_evBoxOk 6 ⟨6291, 6323, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_233 :
    b6r5c_03ba_evBoxOk 6 ⟨6323, 6355, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_234 :
    b6r5c_03ba_evBoxOk 6 ⟨6355, 6387, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_235 :
    b6r5c_03ba_evBoxOk 6 ⟨6387, 6419, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_236 :
    b6r5c_03ba_evBoxOk 6 ⟨6419, 6483, 512, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_237 :
    b6r5c_03ba_evBoxOk 6 ⟨6483, 6547, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_238 :
    b6r5c_03ba_evBoxOk 6 ⟨6547, 6611, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_239 :
    b6r5c_03ba_evBoxOk 6 ⟨6611, 6675, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_240 :
    b6r5c_03ba_evBoxOk 6 ⟨6675, 6739, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_241 :
    b6r5c_03ba_evBoxOk 6 ⟨6739, 6803, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_242 :
    b6r5c_03ba_evBoxOk 6 ⟨6803, 6867, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_243 :
    b6r5c_03ba_evBoxOk 6 ⟨6867, 6931, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_244 :
    b6r5c_03ba_evBoxOk 6 ⟨6931, 6995, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_245 :
    b6r5c_03ba_evBoxOk 6 ⟨6995, 7059, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_246 :
    b6r5c_03ba_evBoxOk 6 ⟨7059, 7123, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_247 :
    b6r5c_03ba_evBoxOk 6 ⟨7123, 7187, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_248 :
    b6r5c_03ba_evBoxOk 6 ⟨7187, 7251, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_249 :
    b6r5c_03ba_evBoxOk 6 ⟨7251, 7315, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_250 :
    b6r5c_03ba_evBoxOk 6 ⟨7315, 7379, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_251 :
    b6r5c_03ba_evBoxOk 6 ⟨7379, 7443, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_252 :
    b6r5c_03ba_evBoxOk 6 ⟨7443, 7507, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_253 :
    b6r5c_03ba_evBoxOk 6 ⟨7507, 7571, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_254 :
    b6r5c_03ba_evBoxOk 6 ⟨7571, 7635, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_255 :
    b6r5c_03ba_evBoxOk 6 ⟨7635, 7699, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_256 :
    b6r5c_03ba_evBoxOk 6 ⟨7699, 7763, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_257 :
    b6r5c_03ba_evBoxOk 6 ⟨7763, 7827, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_258 :
    b6r5c_03ba_evBoxOk 6 ⟨7827, 7891, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_259 :
    b6r5c_03ba_evBoxOk 6 ⟨7891, 8019, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_260 :
    b6r5c_03ba_evBoxOk 6 ⟨8019, 8147, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_261 :
    b6r5c_03ba_evBoxOk 6 ⟨8147, 8275, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_262 :
    b6r5c_03ba_evBoxOk 6 ⟨8275, 8403, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_263 :
    b6r5c_03ba_evBoxOk 6 ⟨8403, 8531, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_264 :
    b6r5c_03ba_evBoxOk 6 ⟨8531, 8659, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_265 :
    b6r5c_03ba_evBoxOk 6 ⟨8659, 8787, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_266 :
    b6r5c_03ba_evBoxOk 6 ⟨8787, 8915, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_267 :
    b6r5c_03ba_evBoxOk 6 ⟨8915, 9043, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_268 :
    b6r5c_03ba_evBoxOk 6 ⟨9043, 9171, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_269 :
    b6r5c_03ba_evBoxOk 6 ⟨9171, 9299, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_270 :
    b6r5c_03ba_evBoxOk 6 ⟨9299, 9427, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_271 :
    b6r5c_03ba_evBoxOk 6 ⟨9427, 9555, 512, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_272 :
    b6r5c_03ba_evBoxOk 6 ⟨9555, 9683, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_273 :
    b6r5c_03ba_evBoxOk 6 ⟨9683, 9811, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_274 :
    b6r5c_03ba_evBoxOk 6 ⟨9811, 9939, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_275 :
    b6r5c_03ba_evBoxOk 6 ⟨9939, 10067, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_276 :
    b6r5c_03ba_evBoxOk 6 ⟨10067, 10195, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_277 :
    b6r5c_03ba_evBoxOk 6 ⟨10195, 10451, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_278 :
    b6r5c_03ba_evBoxOk 6 ⟨10451, 10707, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_279 :
    b6r5c_03ba_evBoxOk 6 ⟨10707, 10963, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_280 :
    b6r5c_03ba_evBoxOk 6 ⟨10963, 11219, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_281 :
    b6r5c_03ba_evBoxOk 6 ⟨11219, 11475, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_282 :
    b6r5c_03ba_evBoxOk 6 ⟨11475, 11731, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_283 :
    b6r5c_03ba_evBoxOk 6 ⟨11731, 11987, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_284 :
    b6r5c_03ba_evBoxOk 6 ⟨11987, 12243, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_285 :
    b6r5c_03ba_evBoxOk 6 ⟨12243, 12499, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_286 :
    b6r5c_03ba_evBoxOk 6 ⟨12499, 12755, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_287 :
    b6r5c_03ba_evBoxOk 6 ⟨12755, 13011, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_288 :
    b6r5c_03ba_evBoxOk 6 ⟨13011, 13267, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_289 :
    b6r5c_03ba_evBoxOk 6 ⟨13267, 13523, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_290 :
    b6r5c_03ba_evBoxOk 6 ⟨13523, 13779, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_291 :
    b6r5c_03ba_evBoxOk 6 ⟨13779, 14035, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_292 :
    b6r5c_03ba_evBoxOk 6 ⟨14035, 14291, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_293 :
    b6r5c_03ba_evBoxOk 6 ⟨14291, 14547, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_294 :
    b6r5c_03ba_evBoxOk 6 ⟨14547, 14803, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_295 :
    b6r5c_03ba_evBoxOk 6 ⟨14803, 15315, 512, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_296 :
    b6r5c_03ba_evBoxOk 6 ⟨15315, 15827, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_297 :
    b6r5c_03ba_evBoxOk 6 ⟨15827, 16339, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_298 :
    b6r5c_03ba_evBoxOk 6 ⟨16339, 16851, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_299 :
    b6r5c_03ba_evBoxOk 6 ⟨16851, 17363, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_300 :
    b6r5c_03ba_evBoxOk 6 ⟨17363, 17875, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_301 :
    b6r5c_03ba_evBoxOk 6 ⟨17875, 18387, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_302 :
    b6r5c_03ba_evBoxOk 6 ⟨18387, 18899, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_303 :
    b6r5c_03ba_evBoxOk 6 ⟨18899, 19411, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_304 :
    b6r5c_03ba_evBoxOk 6 ⟨19411, 19923, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_305 :
    b6r5c_03ba_evBoxOk 6 ⟨19923, 20435, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_306 :
    b6r5c_03ba_evBoxOk 6 ⟨20435, 20947, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_307 :
    b6r5c_03ba_evBoxOk 6 ⟨20947, 21459, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_308 :
    b6r5c_03ba_evBoxOk 6 ⟨21459, 21971, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_309 :
    b6r5c_03ba_evBoxOk 6 ⟨21971, 22483, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_310 :
    b6r5c_03ba_evBoxOk 6 ⟨22483, 22995, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_311 :
    b6r5c_03ba_evBoxOk 6 ⟨22995, 23507, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_312 :
    b6r5c_03ba_evBoxOk 6 ⟨23507, 24019, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_313 :
    b6r5c_03ba_evBoxOk 6 ⟨24019, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      4247 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      7 1 (b6r5c_03ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_59 <|
  hr
private theorem b6r5c_03ba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      4683 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      4247 512 (b6r5c_03ba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_119 <|
  hr
private theorem b6r5c_03ba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      5267 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      4683 512 (b6r5c_03ba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_179 <|
  hr
private theorem b6r5c_03ba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      6675 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      5267 512 (b6r5c_03ba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_239 <|
  hr
private theorem b6r5c_03ba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      17363 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      6675 512 (b6r5c_03ba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_299 <|
  hr
private theorem b6r5c_03ba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      17363 512 b6r5c_03ba_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03ba_ev6_313 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r5c_03ba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03ba_m11 b6r5c_03ba_m12 b6r5c_03ba_m22
      b6r5c_03ba_m11Col b6r5c_03ba_m12Col b6r5c_03ba_m22Col
      b6r5c_03ba_hsI b6r5c_03ba_hσI b6r5c_03ba_heI
      6 48 1
      7 1 b6r5c_03ba_ev6_boxes = true :=
  b6r5c_03ba_ev6_ok_s0 <|
  b6r5c_03ba_ev6_ok_s1 <|
  b6r5c_03ba_ev6_ok_s2 <|
  b6r5c_03ba_ev6_ok_s3 <|
  b6r5c_03ba_ev6_ok_s4 <|
  b6r5c_03ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
