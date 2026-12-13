/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103aCore

/-!
# Mixed Even Chunk 3 for `[0.5177,0.51805]x[1.397,1.3975]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r1_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03a_ev6_0 :
    b6r1_03a_evBoxOk 6 ⟨3584, 3585, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_1 :
    b6r1_03a_evBoxOk 6 ⟨3585, 3587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_2 :
    b6r1_03a_evBoxOk 6 ⟨3587, 3589, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_3 :
    b6r1_03a_evBoxOk 6 ⟨3589, 3591, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_4 :
    b6r1_03a_evBoxOk 6 ⟨3591, 3593, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_5 :
    b6r1_03a_evBoxOk 6 ⟨3593, 3595, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_6 :
    b6r1_03a_evBoxOk 6 ⟨3595, 3597, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_7 :
    b6r1_03a_evBoxOk 6 ⟨3597, 3599, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_8 :
    b6r1_03a_evBoxOk 6 ⟨3599, 3601, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_9 :
    b6r1_03a_evBoxOk 6 ⟨3601, 3603, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_10 :
    b6r1_03a_evBoxOk 6 ⟨3603, 3607, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_11 :
    b6r1_03a_evBoxOk 6 ⟨3607, 3611, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_12 :
    b6r1_03a_evBoxOk 6 ⟨3611, 3615, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_13 :
    b6r1_03a_evBoxOk 6 ⟨3615, 3619, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_14 :
    b6r1_03a_evBoxOk 6 ⟨3619, 3627, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_15 :
    b6r1_03a_evBoxOk 6 ⟨3627, 3635, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_16 :
    b6r1_03a_evBoxOk 6 ⟨3635, 3643, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_17 :
    b6r1_03a_evBoxOk 6 ⟨3643, 3651, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_18 :
    b6r1_03a_evBoxOk 6 ⟨3651, 3659, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_19 :
    b6r1_03a_evBoxOk 6 ⟨3659, 3667, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_20 :
    b6r1_03a_evBoxOk 6 ⟨3667, 3675, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_21 :
    b6r1_03a_evBoxOk 6 ⟨3675, 3683, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_22 :
    b6r1_03a_evBoxOk 6 ⟨3683, 3699, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_23 :
    b6r1_03a_evBoxOk 6 ⟨3699, 3715, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_24 :
    b6r1_03a_evBoxOk 6 ⟨3715, 3731, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_25 :
    b6r1_03a_evBoxOk 6 ⟨3731, 3747, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_26 :
    b6r1_03a_evBoxOk 6 ⟨3747, 3763, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_27 :
    b6r1_03a_evBoxOk 6 ⟨3763, 3779, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_28 :
    b6r1_03a_evBoxOk 6 ⟨3779, 3795, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_29 :
    b6r1_03a_evBoxOk 6 ⟨3795, 3811, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_30 :
    b6r1_03a_evBoxOk 6 ⟨3811, 3827, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_31 :
    b6r1_03a_evBoxOk 6 ⟨3827, 3843, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_32 :
    b6r1_03a_evBoxOk 6 ⟨3843, 3859, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_33 :
    b6r1_03a_evBoxOk 6 ⟨3859, 3875, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_34 :
    b6r1_03a_evBoxOk 6 ⟨3875, 3891, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_35 :
    b6r1_03a_evBoxOk 6 ⟨3891, 3907, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_36 :
    b6r1_03a_evBoxOk 6 ⟨3907, 3923, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_37 :
    b6r1_03a_evBoxOk 6 ⟨3923, 3939, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_38 :
    b6r1_03a_evBoxOk 6 ⟨3939, 3955, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_39 :
    b6r1_03a_evBoxOk 6 ⟨3955, 3971, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_40 :
    b6r1_03a_evBoxOk 6 ⟨3971, 3987, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_41 :
    b6r1_03a_evBoxOk 6 ⟨3987, 4003, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_42 :
    b6r1_03a_evBoxOk 6 ⟨4003, 4019, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_43 :
    b6r1_03a_evBoxOk 6 ⟨4019, 4035, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_44 :
    b6r1_03a_evBoxOk 6 ⟨4035, 4051, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_45 :
    b6r1_03a_evBoxOk 6 ⟨4051, 4067, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_46 :
    b6r1_03a_evBoxOk 6 ⟨4067, 4083, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_47 :
    b6r1_03a_evBoxOk 6 ⟨4083, 4099, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_48 :
    b6r1_03a_evBoxOk 6 ⟨4099, 4115, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_49 :
    b6r1_03a_evBoxOk 6 ⟨4115, 4131, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_50 :
    b6r1_03a_evBoxOk 6 ⟨4131, 4147, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_51 :
    b6r1_03a_evBoxOk 6 ⟨4147, 4163, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_52 :
    b6r1_03a_evBoxOk 6 ⟨4163, 4171, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_53 :
    b6r1_03a_evBoxOk 6 ⟨4171, 4179, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_54 :
    b6r1_03a_evBoxOk 6 ⟨4179, 4187, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_55 :
    b6r1_03a_evBoxOk 6 ⟨4187, 4195, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_56 :
    b6r1_03a_evBoxOk 6 ⟨4195, 4203, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_57 :
    b6r1_03a_evBoxOk 6 ⟨4203, 4211, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_58 :
    b6r1_03a_evBoxOk 6 ⟨4211, 4219, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_59 :
    b6r1_03a_evBoxOk 6 ⟨4219, 4227, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_60 :
    b6r1_03a_evBoxOk 6 ⟨4227, 4235, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_61 :
    b6r1_03a_evBoxOk 6 ⟨4235, 4243, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_62 :
    b6r1_03a_evBoxOk 6 ⟨4243, 4251, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_63 :
    b6r1_03a_evBoxOk 6 ⟨4251, 4259, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_64 :
    b6r1_03a_evBoxOk 6 ⟨4259, 4267, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_65 :
    b6r1_03a_evBoxOk 6 ⟨4267, 4275, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_66 :
    b6r1_03a_evBoxOk 6 ⟨4275, 4283, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_67 :
    b6r1_03a_evBoxOk 6 ⟨4283, 4291, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_68 :
    b6r1_03a_evBoxOk 6 ⟨4291, 4299, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_69 :
    b6r1_03a_evBoxOk 6 ⟨4299, 4307, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_70 :
    b6r1_03a_evBoxOk 6 ⟨4307, 4315, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_71 :
    b6r1_03a_evBoxOk 6 ⟨4315, 4323, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_72 :
    b6r1_03a_evBoxOk 6 ⟨4323, 4331, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_73 :
    b6r1_03a_evBoxOk 6 ⟨4331, 4339, 512, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_74 :
    b6r1_03a_evBoxOk 6 ⟨4339, 4347, 512, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_75 :
    b6r1_03a_evBoxOk 6 ⟨4347, 4355, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_76 :
    b6r1_03a_evBoxOk 6 ⟨4355, 4363, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_77 :
    b6r1_03a_evBoxOk 6 ⟨4363, 4371, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_78 :
    b6r1_03a_evBoxOk 6 ⟨4371, 4379, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_79 :
    b6r1_03a_evBoxOk 6 ⟨4379, 4387, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_80 :
    b6r1_03a_evBoxOk 6 ⟨4387, 4395, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_81 :
    b6r1_03a_evBoxOk 6 ⟨4395, 4403, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_82 :
    b6r1_03a_evBoxOk 6 ⟨4403, 4411, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_83 :
    b6r1_03a_evBoxOk 6 ⟨4411, 4419, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_84 :
    b6r1_03a_evBoxOk 6 ⟨4419, 4427, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_85 :
    b6r1_03a_evBoxOk 6 ⟨4427, 4435, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_86 :
    b6r1_03a_evBoxOk 6 ⟨4435, 4443, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_87 :
    b6r1_03a_evBoxOk 6 ⟨4443, 4451, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_88 :
    b6r1_03a_evBoxOk 6 ⟨4451, 4459, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_89 :
    b6r1_03a_evBoxOk 6 ⟨4459, 4467, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_90 :
    b6r1_03a_evBoxOk 6 ⟨4467, 4475, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_91 :
    b6r1_03a_evBoxOk 6 ⟨4475, 4483, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_92 :
    b6r1_03a_evBoxOk 6 ⟨4483, 4499, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_93 :
    b6r1_03a_evBoxOk 6 ⟨4499, 4515, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_94 :
    b6r1_03a_evBoxOk 6 ⟨4515, 4531, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_95 :
    b6r1_03a_evBoxOk 6 ⟨4531, 4547, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_96 :
    b6r1_03a_evBoxOk 6 ⟨4547, 4563, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_97 :
    b6r1_03a_evBoxOk 6 ⟨4563, 4579, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_98 :
    b6r1_03a_evBoxOk 6 ⟨4579, 4595, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_99 :
    b6r1_03a_evBoxOk 6 ⟨4595, 4611, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_100 :
    b6r1_03a_evBoxOk 6 ⟨4611, 4627, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_101 :
    b6r1_03a_evBoxOk 6 ⟨4627, 4643, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_102 :
    b6r1_03a_evBoxOk 6 ⟨4643, 4659, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_103 :
    b6r1_03a_evBoxOk 6 ⟨4659, 4675, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_104 :
    b6r1_03a_evBoxOk 6 ⟨4675, 4691, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_105 :
    b6r1_03a_evBoxOk 6 ⟨4691, 4707, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_106 :
    b6r1_03a_evBoxOk 6 ⟨4707, 4723, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_107 :
    b6r1_03a_evBoxOk 6 ⟨4723, 4739, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_108 :
    b6r1_03a_evBoxOk 6 ⟨4739, 4755, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_109 :
    b6r1_03a_evBoxOk 6 ⟨4755, 4771, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_110 :
    b6r1_03a_evBoxOk 6 ⟨4771, 4787, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_111 :
    b6r1_03a_evBoxOk 6 ⟨4787, 4803, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_112 :
    b6r1_03a_evBoxOk 6 ⟨4803, 4819, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_113 :
    b6r1_03a_evBoxOk 6 ⟨4819, 4835, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_114 :
    b6r1_03a_evBoxOk 6 ⟨4835, 4851, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_115 :
    b6r1_03a_evBoxOk 6 ⟨4851, 4867, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_116 :
    b6r1_03a_evBoxOk 6 ⟨4867, 4883, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_117 :
    b6r1_03a_evBoxOk 6 ⟨4883, 4899, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_118 :
    b6r1_03a_evBoxOk 6 ⟨4899, 4915, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_119 :
    b6r1_03a_evBoxOk 6 ⟨4915, 4931, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_120 :
    b6r1_03a_evBoxOk 6 ⟨4931, 4947, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_121 :
    b6r1_03a_evBoxOk 6 ⟨4947, 4963, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_122 :
    b6r1_03a_evBoxOk 6 ⟨4963, 4979, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_123 :
    b6r1_03a_evBoxOk 6 ⟨4979, 4995, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_124 :
    b6r1_03a_evBoxOk 6 ⟨4995, 5011, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_125 :
    b6r1_03a_evBoxOk 6 ⟨5011, 5027, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_126 :
    b6r1_03a_evBoxOk 6 ⟨5027, 5043, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_127 :
    b6r1_03a_evBoxOk 6 ⟨5043, 5059, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_128 :
    b6r1_03a_evBoxOk 6 ⟨5059, 5075, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_129 :
    b6r1_03a_evBoxOk 6 ⟨5075, 5091, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_130 :
    b6r1_03a_evBoxOk 6 ⟨5091, 5107, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_131 :
    b6r1_03a_evBoxOk 6 ⟨5107, 5123, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_132 :
    b6r1_03a_evBoxOk 6 ⟨5123, 5131, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_133 :
    b6r1_03a_evBoxOk 6 ⟨5131, 5139, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_134 :
    b6r1_03a_evBoxOk 6 ⟨5139, 5147, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_135 :
    b6r1_03a_evBoxOk 6 ⟨5147, 5155, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_136 :
    b6r1_03a_evBoxOk 6 ⟨5155, 5163, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_137 :
    b6r1_03a_evBoxOk 6 ⟨5163, 5171, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_138 :
    b6r1_03a_evBoxOk 6 ⟨5171, 5179, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_139 :
    b6r1_03a_evBoxOk 6 ⟨5179, 5187, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_140 :
    b6r1_03a_evBoxOk 6 ⟨5187, 5195, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_141 :
    b6r1_03a_evBoxOk 6 ⟨5195, 5203, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_142 :
    b6r1_03a_evBoxOk 6 ⟨5203, 5211, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_143 :
    b6r1_03a_evBoxOk 6 ⟨5211, 5219, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_144 :
    b6r1_03a_evBoxOk 6 ⟨5219, 5227, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_145 :
    b6r1_03a_evBoxOk 6 ⟨5227, 5235, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_146 :
    b6r1_03a_evBoxOk 6 ⟨5235, 5243, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_147 :
    b6r1_03a_evBoxOk 6 ⟨5243, 5251, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_148 :
    b6r1_03a_evBoxOk 6 ⟨5251, 5255, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_149 :
    b6r1_03a_evBoxOk 6 ⟨5255, 5259, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_150 :
    b6r1_03a_evBoxOk 6 ⟨5259, 5263, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_151 :
    b6r1_03a_evBoxOk 6 ⟨5263, 5267, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_152 :
    b6r1_03a_evBoxOk 6 ⟨5267, 5271, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_153 :
    b6r1_03a_evBoxOk 6 ⟨5271, 5275, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_154 :
    b6r1_03a_evBoxOk 6 ⟨5275, 5279, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_155 :
    b6r1_03a_evBoxOk 6 ⟨5279, 5283, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_156 :
    b6r1_03a_evBoxOk 6 ⟨5283, 5287, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_157 :
    b6r1_03a_evBoxOk 6 ⟨5287, 5291, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_158 :
    b6r1_03a_evBoxOk 6 ⟨5291, 5295, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_159 :
    b6r1_03a_evBoxOk 6 ⟨5295, 5299, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_160 :
    b6r1_03a_evBoxOk 6 ⟨5299, 5303, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_161 :
    b6r1_03a_evBoxOk 6 ⟨5303, 5307, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_162 :
    b6r1_03a_evBoxOk 6 ⟨5307, 5311, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_163 :
    b6r1_03a_evBoxOk 6 ⟨5311, 5315, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_164 :
    b6r1_03a_evBoxOk 6 ⟨5315, 5319, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_165 :
    b6r1_03a_evBoxOk 6 ⟨5319, 5323, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_166 :
    b6r1_03a_evBoxOk 6 ⟨5323, 5327, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_167 :
    b6r1_03a_evBoxOk 6 ⟨5327, 5331, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_168 :
    b6r1_03a_evBoxOk 6 ⟨5331, 5335, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_169 :
    b6r1_03a_evBoxOk 6 ⟨5335, 5339, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_170 :
    b6r1_03a_evBoxOk 6 ⟨5339, 5343, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_171 :
    b6r1_03a_evBoxOk 6 ⟨5343, 5347, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_172 :
    b6r1_03a_evBoxOk 6 ⟨5347, 5351, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_173 :
    b6r1_03a_evBoxOk 6 ⟨5351, 5355, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_174 :
    b6r1_03a_evBoxOk 6 ⟨5355, 5363, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_175 :
    b6r1_03a_evBoxOk 6 ⟨5363, 5371, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_176 :
    b6r1_03a_evBoxOk 6 ⟨5371, 5379, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_177 :
    b6r1_03a_evBoxOk 6 ⟨5379, 5387, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_178 :
    b6r1_03a_evBoxOk 6 ⟨5387, 5395, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_179 :
    b6r1_03a_evBoxOk 6 ⟨5395, 5403, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_180 :
    b6r1_03a_evBoxOk 6 ⟨5403, 5411, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_181 :
    b6r1_03a_evBoxOk 6 ⟨5411, 5419, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_182 :
    b6r1_03a_evBoxOk 6 ⟨5419, 5427, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_183 :
    b6r1_03a_evBoxOk 6 ⟨5427, 5435, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_184 :
    b6r1_03a_evBoxOk 6 ⟨5435, 5443, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_185 :
    b6r1_03a_evBoxOk 6 ⟨5443, 5451, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_186 :
    b6r1_03a_evBoxOk 6 ⟨5451, 5459, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_187 :
    b6r1_03a_evBoxOk 6 ⟨5459, 5467, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_188 :
    b6r1_03a_evBoxOk 6 ⟨5467, 5475, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_189 :
    b6r1_03a_evBoxOk 6 ⟨5475, 5483, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_190 :
    b6r1_03a_evBoxOk 6 ⟨5483, 5491, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_191 :
    b6r1_03a_evBoxOk 6 ⟨5491, 5499, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_192 :
    b6r1_03a_evBoxOk 6 ⟨5499, 5507, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_193 :
    b6r1_03a_evBoxOk 6 ⟨5507, 5523, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_194 :
    b6r1_03a_evBoxOk 6 ⟨5523, 5539, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_195 :
    b6r1_03a_evBoxOk 6 ⟨5539, 5555, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_196 :
    b6r1_03a_evBoxOk 6 ⟨5555, 5571, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_197 :
    b6r1_03a_evBoxOk 6 ⟨5571, 5587, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_198 :
    b6r1_03a_evBoxOk 6 ⟨5587, 5603, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_199 :
    b6r1_03a_evBoxOk 6 ⟨5603, 5619, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_200 :
    b6r1_03a_evBoxOk 6 ⟨5619, 5635, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_201 :
    b6r1_03a_evBoxOk 6 ⟨5635, 5651, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_202 :
    b6r1_03a_evBoxOk 6 ⟨5651, 5667, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_203 :
    b6r1_03a_evBoxOk 6 ⟨5667, 5683, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_204 :
    b6r1_03a_evBoxOk 6 ⟨5683, 5699, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_205 :
    b6r1_03a_evBoxOk 6 ⟨5699, 5715, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_206 :
    b6r1_03a_evBoxOk 6 ⟨5715, 5731, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_207 :
    b6r1_03a_evBoxOk 6 ⟨5731, 5747, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_208 :
    b6r1_03a_evBoxOk 6 ⟨5747, 5763, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_209 :
    b6r1_03a_evBoxOk 6 ⟨5763, 5779, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_210 :
    b6r1_03a_evBoxOk 6 ⟨5779, 5795, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_211 :
    b6r1_03a_evBoxOk 6 ⟨5795, 5811, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_212 :
    b6r1_03a_evBoxOk 6 ⟨5811, 5827, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_213 :
    b6r1_03a_evBoxOk 6 ⟨5827, 5843, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_214 :
    b6r1_03a_evBoxOk 6 ⟨5843, 5859, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_215 :
    b6r1_03a_evBoxOk 6 ⟨5859, 5875, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_216 :
    b6r1_03a_evBoxOk 6 ⟨5875, 5891, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_217 :
    b6r1_03a_evBoxOk 6 ⟨5891, 5907, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_218 :
    b6r1_03a_evBoxOk 6 ⟨5907, 5923, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_219 :
    b6r1_03a_evBoxOk 6 ⟨5923, 5939, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_220 :
    b6r1_03a_evBoxOk 6 ⟨5939, 5955, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_221 :
    b6r1_03a_evBoxOk 6 ⟨5955, 5971, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_222 :
    b6r1_03a_evBoxOk 6 ⟨5971, 5987, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_223 :
    b6r1_03a_evBoxOk 6 ⟨5987, 6003, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_224 :
    b6r1_03a_evBoxOk 6 ⟨6003, 6019, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_225 :
    b6r1_03a_evBoxOk 6 ⟨6019, 6035, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_226 :
    b6r1_03a_evBoxOk 6 ⟨6035, 6051, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_227 :
    b6r1_03a_evBoxOk 6 ⟨6051, 6067, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_228 :
    b6r1_03a_evBoxOk 6 ⟨6067, 6083, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_229 :
    b6r1_03a_evBoxOk 6 ⟨6083, 6099, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_230 :
    b6r1_03a_evBoxOk 6 ⟨6099, 6115, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_231 :
    b6r1_03a_evBoxOk 6 ⟨6115, 6131, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_232 :
    b6r1_03a_evBoxOk 6 ⟨6131, 6147, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_233 :
    b6r1_03a_evBoxOk 6 ⟨6147, 6163, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_234 :
    b6r1_03a_evBoxOk 6 ⟨6163, 6179, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_235 :
    b6r1_03a_evBoxOk 6 ⟨6179, 6195, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_236 :
    b6r1_03a_evBoxOk 6 ⟨6195, 6211, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_237 :
    b6r1_03a_evBoxOk 6 ⟨6211, 6227, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_238 :
    b6r1_03a_evBoxOk 6 ⟨6227, 6243, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_239 :
    b6r1_03a_evBoxOk 6 ⟨6243, 6259, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_240 :
    b6r1_03a_evBoxOk 6 ⟨6259, 6275, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_241 :
    b6r1_03a_evBoxOk 6 ⟨6275, 6291, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_242 :
    b6r1_03a_evBoxOk 6 ⟨6291, 6307, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_243 :
    b6r1_03a_evBoxOk 6 ⟨6307, 6323, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_244 :
    b6r1_03a_evBoxOk 6 ⟨6323, 6339, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_245 :
    b6r1_03a_evBoxOk 6 ⟨6339, 6355, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_246 :
    b6r1_03a_evBoxOk 6 ⟨6355, 6371, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_247 :
    b6r1_03a_evBoxOk 6 ⟨6371, 6387, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_248 :
    b6r1_03a_evBoxOk 6 ⟨6387, 6403, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_249 :
    b6r1_03a_evBoxOk 6 ⟨6403, 6419, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_250 :
    b6r1_03a_evBoxOk 6 ⟨6419, 6435, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_251 :
    b6r1_03a_evBoxOk 6 ⟨6435, 6451, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_252 :
    b6r1_03a_evBoxOk 6 ⟨6451, 6467, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_253 :
    b6r1_03a_evBoxOk 6 ⟨6467, 6483, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_254 :
    b6r1_03a_evBoxOk 6 ⟨6483, 6515, 512, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_255 :
    b6r1_03a_evBoxOk 6 ⟨6515, 6547, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_256 :
    b6r1_03a_evBoxOk 6 ⟨6547, 6579, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_257 :
    b6r1_03a_evBoxOk 6 ⟨6579, 6611, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_258 :
    b6r1_03a_evBoxOk 6 ⟨6611, 6643, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_259 :
    b6r1_03a_evBoxOk 6 ⟨6643, 6675, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_260 :
    b6r1_03a_evBoxOk 6 ⟨6675, 6707, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_261 :
    b6r1_03a_evBoxOk 6 ⟨6707, 6739, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_262 :
    b6r1_03a_evBoxOk 6 ⟨6739, 6771, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_263 :
    b6r1_03a_evBoxOk 6 ⟨6771, 6803, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_264 :
    b6r1_03a_evBoxOk 6 ⟨6803, 6835, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_265 :
    b6r1_03a_evBoxOk 6 ⟨6835, 6867, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_266 :
    b6r1_03a_evBoxOk 6 ⟨6867, 6899, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_267 :
    b6r1_03a_evBoxOk 6 ⟨6899, 6931, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_268 :
    b6r1_03a_evBoxOk 6 ⟨6931, 6963, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_269 :
    b6r1_03a_evBoxOk 6 ⟨6963, 6995, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_270 :
    b6r1_03a_evBoxOk 6 ⟨6995, 7027, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_271 :
    b6r1_03a_evBoxOk 6 ⟨7027, 7059, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_272 :
    b6r1_03a_evBoxOk 6 ⟨7059, 7123, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_273 :
    b6r1_03a_evBoxOk 6 ⟨7123, 7187, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_274 :
    b6r1_03a_evBoxOk 6 ⟨7187, 7251, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_275 :
    b6r1_03a_evBoxOk 6 ⟨7251, 7315, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_276 :
    b6r1_03a_evBoxOk 6 ⟨7315, 7379, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_277 :
    b6r1_03a_evBoxOk 6 ⟨7379, 7443, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_278 :
    b6r1_03a_evBoxOk 6 ⟨7443, 7507, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_279 :
    b6r1_03a_evBoxOk 6 ⟨7507, 7571, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_280 :
    b6r1_03a_evBoxOk 6 ⟨7571, 7635, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_281 :
    b6r1_03a_evBoxOk 6 ⟨7635, 7699, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_282 :
    b6r1_03a_evBoxOk 6 ⟨7699, 7763, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_283 :
    b6r1_03a_evBoxOk 6 ⟨7763, 7827, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_284 :
    b6r1_03a_evBoxOk 6 ⟨7827, 7891, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_285 :
    b6r1_03a_evBoxOk 6 ⟨7891, 7955, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_286 :
    b6r1_03a_evBoxOk 6 ⟨7955, 8019, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_287 :
    b6r1_03a_evBoxOk 6 ⟨8019, 8147, 512, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_288 :
    b6r1_03a_evBoxOk 6 ⟨8147, 8275, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_289 :
    b6r1_03a_evBoxOk 6 ⟨8275, 8403, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_290 :
    b6r1_03a_evBoxOk 6 ⟨8403, 8531, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_291 :
    b6r1_03a_evBoxOk 6 ⟨8531, 8659, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_292 :
    b6r1_03a_evBoxOk 6 ⟨8659, 8787, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_293 :
    b6r1_03a_evBoxOk 6 ⟨8787, 8915, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_294 :
    b6r1_03a_evBoxOk 6 ⟨8915, 9043, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_295 :
    b6r1_03a_evBoxOk 6 ⟨9043, 9171, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_296 :
    b6r1_03a_evBoxOk 6 ⟨9171, 9299, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_297 :
    b6r1_03a_evBoxOk 6 ⟨9299, 9427, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_298 :
    b6r1_03a_evBoxOk 6 ⟨9427, 9555, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_299 :
    b6r1_03a_evBoxOk 6 ⟨9555, 9683, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_300 :
    b6r1_03a_evBoxOk 6 ⟨9683, 9811, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_301 :
    b6r1_03a_evBoxOk 6 ⟨9811, 9939, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_302 :
    b6r1_03a_evBoxOk 6 ⟨9939, 10195, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_303 :
    b6r1_03a_evBoxOk 6 ⟨10195, 10451, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_304 :
    b6r1_03a_evBoxOk 6 ⟨10451, 10707, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_305 :
    b6r1_03a_evBoxOk 6 ⟨10707, 10963, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_306 :
    b6r1_03a_evBoxOk 6 ⟨10963, 11219, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_307 :
    b6r1_03a_evBoxOk 6 ⟨11219, 11475, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_308 :
    b6r1_03a_evBoxOk 6 ⟨11475, 11731, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_309 :
    b6r1_03a_evBoxOk 6 ⟨11731, 11987, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_310 :
    b6r1_03a_evBoxOk 6 ⟨11987, 12243, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_311 :
    b6r1_03a_evBoxOk 6 ⟨12243, 12499, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_312 :
    b6r1_03a_evBoxOk 6 ⟨12499, 12755, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_313 :
    b6r1_03a_evBoxOk 6 ⟨12755, 13011, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_314 :
    b6r1_03a_evBoxOk 6 ⟨13011, 13267, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_315 :
    b6r1_03a_evBoxOk 6 ⟨13267, 13523, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_316 :
    b6r1_03a_evBoxOk 6 ⟨13523, 13779, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_317 :
    b6r1_03a_evBoxOk 6 ⟨13779, 14035, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_318 :
    b6r1_03a_evBoxOk 6 ⟨14035, 14547, 512, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_319 :
    b6r1_03a_evBoxOk 6 ⟨14547, 15059, 512, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_320 :
    b6r1_03a_evBoxOk 6 ⟨15059, 15571, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_321 :
    b6r1_03a_evBoxOk 6 ⟨15571, 16083, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_322 :
    b6r1_03a_evBoxOk 6 ⟨16083, 16595, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_323 :
    b6r1_03a_evBoxOk 6 ⟨16595, 17107, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_324 :
    b6r1_03a_evBoxOk 6 ⟨17107, 17619, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_325 :
    b6r1_03a_evBoxOk 6 ⟨17619, 18131, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_326 :
    b6r1_03a_evBoxOk 6 ⟨18131, 18643, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_327 :
    b6r1_03a_evBoxOk 6 ⟨18643, 19155, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_328 :
    b6r1_03a_evBoxOk 6 ⟨19155, 19667, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_329 :
    b6r1_03a_evBoxOk 6 ⟨19667, 20179, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_330 :
    b6r1_03a_evBoxOk 6 ⟨20179, 20691, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_331 :
    b6r1_03a_evBoxOk 6 ⟨20691, 21203, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_332 :
    b6r1_03a_evBoxOk 6 ⟨21203, 21715, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_333 :
    b6r1_03a_evBoxOk 6 ⟨21715, 22227, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_334 :
    b6r1_03a_evBoxOk 6 ⟨22227, 22739, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_335 :
    b6r1_03a_evBoxOk 6 ⟨22739, 23763, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_336 :
    b6r1_03a_evBoxOk 6 ⟨23763, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      4227 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      7 1 (b6r1_03a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_59 <|
  hr
private theorem b6r1_03a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      4931 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      4227 512 (b6r1_03a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_119 <|
  hr
private theorem b6r1_03a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      5403 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      4931 512 (b6r1_03a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_179 <|
  hr
private theorem b6r1_03a_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      6259 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      5403 512 (b6r1_03a_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_239 <|
  hr
private theorem b6r1_03a_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      9683 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      6259 512 (b6r1_03a_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_299 <|
  hr
private theorem b6r1_03a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      9683 512 b6r1_03a_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03a_ev6_336 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r1_03a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03a_m11 b6r1_03a_m12 b6r1_03a_m22
      b6r1_03a_m11Col b6r1_03a_m12Col b6r1_03a_m22Col
      b6r1_03a_hsI b6r1_03a_hσI b6r1_03a_heI
      6 48 1
      7 1 b6r1_03a_ev6_boxes = true :=
  b6r1_03a_ev6_ok_s0 <|
  b6r1_03a_ev6_ok_s1 <|
  b6r1_03a_ev6_ok_s2 <|
  b6r1_03a_ev6_ok_s3 <|
  b6r1_03a_ev6_ok_s4 <|
  b6r1_03a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
