/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102baCore

/-!
# Mixed Even Chunk 3 for `[0.51805,0.518225]x[1.3965,1.397]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r1_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02ba_ev6_0 :
    b6r1_02ba_evBoxOk 6 ⟨1792, 1793, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_1 :
    b6r1_02ba_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_2 :
    b6r1_02ba_evBoxOk 6 ⟨1794, 1795, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_3 :
    b6r1_02ba_evBoxOk 6 ⟨3590, 3591, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_4 :
    b6r1_02ba_evBoxOk 6 ⟨3591, 3592, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_5 :
    b6r1_02ba_evBoxOk 6 ⟨3592, 3593, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_6 :
    b6r1_02ba_evBoxOk 6 ⟨3593, 3594, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_7 :
    b6r1_02ba_evBoxOk 6 ⟨3594, 3595, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_8 :
    b6r1_02ba_evBoxOk 6 ⟨3595, 3597, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_9 :
    b6r1_02ba_evBoxOk 6 ⟨3597, 3599, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_10 :
    b6r1_02ba_evBoxOk 6 ⟨3599, 3601, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_11 :
    b6r1_02ba_evBoxOk 6 ⟨3601, 3603, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_12 :
    b6r1_02ba_evBoxOk 6 ⟨3603, 3607, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_13 :
    b6r1_02ba_evBoxOk 6 ⟨3607, 3611, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_14 :
    b6r1_02ba_evBoxOk 6 ⟨3611, 3615, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_15 :
    b6r1_02ba_evBoxOk 6 ⟨3615, 3619, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_16 :
    b6r1_02ba_evBoxOk 6 ⟨3619, 3623, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_17 :
    b6r1_02ba_evBoxOk 6 ⟨3623, 3631, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_18 :
    b6r1_02ba_evBoxOk 6 ⟨3631, 3639, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_19 :
    b6r1_02ba_evBoxOk 6 ⟨3639, 3647, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_20 :
    b6r1_02ba_evBoxOk 6 ⟨3647, 3655, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_21 :
    b6r1_02ba_evBoxOk 6 ⟨3655, 3663, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_22 :
    b6r1_02ba_evBoxOk 6 ⟨3663, 3671, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_23 :
    b6r1_02ba_evBoxOk 6 ⟨3671, 3679, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_24 :
    b6r1_02ba_evBoxOk 6 ⟨3679, 3687, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_25 :
    b6r1_02ba_evBoxOk 6 ⟨3687, 3703, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_26 :
    b6r1_02ba_evBoxOk 6 ⟨3703, 3719, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_27 :
    b6r1_02ba_evBoxOk 6 ⟨3719, 3735, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_28 :
    b6r1_02ba_evBoxOk 6 ⟨3735, 3751, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_29 :
    b6r1_02ba_evBoxOk 6 ⟨3751, 3767, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_30 :
    b6r1_02ba_evBoxOk 6 ⟨3767, 3783, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_31 :
    b6r1_02ba_evBoxOk 6 ⟨3783, 3799, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_32 :
    b6r1_02ba_evBoxOk 6 ⟨3799, 3815, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_33 :
    b6r1_02ba_evBoxOk 6 ⟨3815, 3831, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_34 :
    b6r1_02ba_evBoxOk 6 ⟨3831, 3847, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_35 :
    b6r1_02ba_evBoxOk 6 ⟨3847, 3863, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_36 :
    b6r1_02ba_evBoxOk 6 ⟨3863, 3879, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_37 :
    b6r1_02ba_evBoxOk 6 ⟨3879, 3895, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_38 :
    b6r1_02ba_evBoxOk 6 ⟨3895, 3911, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_39 :
    b6r1_02ba_evBoxOk 6 ⟨3911, 3927, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_40 :
    b6r1_02ba_evBoxOk 6 ⟨3927, 3943, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_41 :
    b6r1_02ba_evBoxOk 6 ⟨3943, 3959, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_42 :
    b6r1_02ba_evBoxOk 6 ⟨3959, 3975, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_43 :
    b6r1_02ba_evBoxOk 6 ⟨3975, 3991, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_44 :
    b6r1_02ba_evBoxOk 6 ⟨3991, 4007, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_45 :
    b6r1_02ba_evBoxOk 6 ⟨4007, 4023, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_46 :
    b6r1_02ba_evBoxOk 6 ⟨4023, 4039, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_47 :
    b6r1_02ba_evBoxOk 6 ⟨4039, 4055, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_48 :
    b6r1_02ba_evBoxOk 6 ⟨4055, 4071, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_49 :
    b6r1_02ba_evBoxOk 6 ⟨4071, 4087, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_50 :
    b6r1_02ba_evBoxOk 6 ⟨4087, 4103, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_51 :
    b6r1_02ba_evBoxOk 6 ⟨4103, 4119, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_52 :
    b6r1_02ba_evBoxOk 6 ⟨4119, 4135, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_53 :
    b6r1_02ba_evBoxOk 6 ⟨4135, 4151, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_54 :
    b6r1_02ba_evBoxOk 6 ⟨4151, 4159, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_55 :
    b6r1_02ba_evBoxOk 6 ⟨4159, 4167, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_56 :
    b6r1_02ba_evBoxOk 6 ⟨4167, 4175, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_57 :
    b6r1_02ba_evBoxOk 6 ⟨4175, 4183, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_58 :
    b6r1_02ba_evBoxOk 6 ⟨4183, 4191, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_59 :
    b6r1_02ba_evBoxOk 6 ⟨4191, 4199, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_60 :
    b6r1_02ba_evBoxOk 6 ⟨4199, 4207, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_61 :
    b6r1_02ba_evBoxOk 6 ⟨4207, 4215, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_62 :
    b6r1_02ba_evBoxOk 6 ⟨4215, 4223, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_63 :
    b6r1_02ba_evBoxOk 6 ⟨4223, 4231, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_64 :
    b6r1_02ba_evBoxOk 6 ⟨4231, 4239, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_65 :
    b6r1_02ba_evBoxOk 6 ⟨4239, 4247, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_66 :
    b6r1_02ba_evBoxOk 6 ⟨4247, 4255, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_67 :
    b6r1_02ba_evBoxOk 6 ⟨4255, 4263, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_68 :
    b6r1_02ba_evBoxOk 6 ⟨4263, 4271, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_69 :
    b6r1_02ba_evBoxOk 6 ⟨4271, 4279, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_70 :
    b6r1_02ba_evBoxOk 6 ⟨4279, 4287, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_71 :
    b6r1_02ba_evBoxOk 6 ⟨4287, 4295, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_72 :
    b6r1_02ba_evBoxOk 6 ⟨4295, 4303, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_73 :
    b6r1_02ba_evBoxOk 6 ⟨4303, 4311, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_74 :
    b6r1_02ba_evBoxOk 6 ⟨4311, 4319, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_75 :
    b6r1_02ba_evBoxOk 6 ⟨4319, 4323, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_76 :
    b6r1_02ba_evBoxOk 6 ⟨4323, 4327, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_77 :
    b6r1_02ba_evBoxOk 6 ⟨4327, 4331, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_78 :
    b6r1_02ba_evBoxOk 6 ⟨4331, 4335, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_79 :
    b6r1_02ba_evBoxOk 6 ⟨4335, 4339, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_80 :
    b6r1_02ba_evBoxOk 6 ⟨4339, 4343, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_81 :
    b6r1_02ba_evBoxOk 6 ⟨4343, 4347, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_82 :
    b6r1_02ba_evBoxOk 6 ⟨4347, 4351, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_83 :
    b6r1_02ba_evBoxOk 6 ⟨4351, 4355, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_84 :
    b6r1_02ba_evBoxOk 6 ⟨4355, 4363, 512, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_85 :
    b6r1_02ba_evBoxOk 6 ⟨4363, 4371, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_86 :
    b6r1_02ba_evBoxOk 6 ⟨4371, 4379, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_87 :
    b6r1_02ba_evBoxOk 6 ⟨4379, 4387, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_88 :
    b6r1_02ba_evBoxOk 6 ⟨4387, 4395, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_89 :
    b6r1_02ba_evBoxOk 6 ⟨4395, 4403, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_90 :
    b6r1_02ba_evBoxOk 6 ⟨4403, 4411, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_91 :
    b6r1_02ba_evBoxOk 6 ⟨4411, 4419, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_92 :
    b6r1_02ba_evBoxOk 6 ⟨4419, 4427, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_93 :
    b6r1_02ba_evBoxOk 6 ⟨4427, 4435, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_94 :
    b6r1_02ba_evBoxOk 6 ⟨4435, 4443, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_95 :
    b6r1_02ba_evBoxOk 6 ⟨4443, 4451, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_96 :
    b6r1_02ba_evBoxOk 6 ⟨4451, 4459, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_97 :
    b6r1_02ba_evBoxOk 6 ⟨4459, 4467, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_98 :
    b6r1_02ba_evBoxOk 6 ⟨4467, 4475, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_99 :
    b6r1_02ba_evBoxOk 6 ⟨4475, 4483, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_100 :
    b6r1_02ba_evBoxOk 6 ⟨4483, 4499, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_101 :
    b6r1_02ba_evBoxOk 6 ⟨4499, 4515, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_102 :
    b6r1_02ba_evBoxOk 6 ⟨4515, 4531, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_103 :
    b6r1_02ba_evBoxOk 6 ⟨4531, 4547, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_104 :
    b6r1_02ba_evBoxOk 6 ⟨4547, 4563, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_105 :
    b6r1_02ba_evBoxOk 6 ⟨4563, 4579, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_106 :
    b6r1_02ba_evBoxOk 6 ⟨4579, 4595, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_107 :
    b6r1_02ba_evBoxOk 6 ⟨4595, 4611, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_108 :
    b6r1_02ba_evBoxOk 6 ⟨4611, 4627, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_109 :
    b6r1_02ba_evBoxOk 6 ⟨4627, 4643, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_110 :
    b6r1_02ba_evBoxOk 6 ⟨4643, 4659, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_111 :
    b6r1_02ba_evBoxOk 6 ⟨4659, 4675, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_112 :
    b6r1_02ba_evBoxOk 6 ⟨4675, 4691, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_113 :
    b6r1_02ba_evBoxOk 6 ⟨4691, 4707, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_114 :
    b6r1_02ba_evBoxOk 6 ⟨4707, 4723, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_115 :
    b6r1_02ba_evBoxOk 6 ⟨4723, 4739, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_116 :
    b6r1_02ba_evBoxOk 6 ⟨4739, 4755, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_117 :
    b6r1_02ba_evBoxOk 6 ⟨4755, 4771, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_118 :
    b6r1_02ba_evBoxOk 6 ⟨4771, 4787, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_119 :
    b6r1_02ba_evBoxOk 6 ⟨4787, 4803, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_120 :
    b6r1_02ba_evBoxOk 6 ⟨4803, 4819, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_121 :
    b6r1_02ba_evBoxOk 6 ⟨4819, 4835, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_122 :
    b6r1_02ba_evBoxOk 6 ⟨4835, 4851, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_123 :
    b6r1_02ba_evBoxOk 6 ⟨4851, 4867, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_124 :
    b6r1_02ba_evBoxOk 6 ⟨4867, 4883, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_125 :
    b6r1_02ba_evBoxOk 6 ⟨4883, 4899, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_126 :
    b6r1_02ba_evBoxOk 6 ⟨4899, 4915, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_127 :
    b6r1_02ba_evBoxOk 6 ⟨4915, 4931, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_128 :
    b6r1_02ba_evBoxOk 6 ⟨4931, 4947, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_129 :
    b6r1_02ba_evBoxOk 6 ⟨4947, 4963, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_130 :
    b6r1_02ba_evBoxOk 6 ⟨4963, 4979, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_131 :
    b6r1_02ba_evBoxOk 6 ⟨4979, 4995, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_132 :
    b6r1_02ba_evBoxOk 6 ⟨4995, 5011, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_133 :
    b6r1_02ba_evBoxOk 6 ⟨5011, 5027, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_134 :
    b6r1_02ba_evBoxOk 6 ⟨5027, 5043, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_135 :
    b6r1_02ba_evBoxOk 6 ⟨5043, 5059, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_136 :
    b6r1_02ba_evBoxOk 6 ⟨5059, 5075, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_137 :
    b6r1_02ba_evBoxOk 6 ⟨5075, 5091, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_138 :
    b6r1_02ba_evBoxOk 6 ⟨5091, 5107, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_139 :
    b6r1_02ba_evBoxOk 6 ⟨5107, 5123, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_140 :
    b6r1_02ba_evBoxOk 6 ⟨5123, 5131, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_141 :
    b6r1_02ba_evBoxOk 6 ⟨5131, 5139, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_142 :
    b6r1_02ba_evBoxOk 6 ⟨5139, 5147, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_143 :
    b6r1_02ba_evBoxOk 6 ⟨5147, 5155, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_144 :
    b6r1_02ba_evBoxOk 6 ⟨5155, 5163, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_145 :
    b6r1_02ba_evBoxOk 6 ⟨5163, 5171, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_146 :
    b6r1_02ba_evBoxOk 6 ⟨5171, 5179, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_147 :
    b6r1_02ba_evBoxOk 6 ⟨5179, 5187, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_148 :
    b6r1_02ba_evBoxOk 6 ⟨5187, 5195, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_149 :
    b6r1_02ba_evBoxOk 6 ⟨5195, 5203, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_150 :
    b6r1_02ba_evBoxOk 6 ⟨5203, 5211, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_151 :
    b6r1_02ba_evBoxOk 6 ⟨5211, 5219, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_152 :
    b6r1_02ba_evBoxOk 6 ⟨5219, 5227, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_153 :
    b6r1_02ba_evBoxOk 6 ⟨5227, 5235, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_154 :
    b6r1_02ba_evBoxOk 6 ⟨5235, 5243, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_155 :
    b6r1_02ba_evBoxOk 6 ⟨5243, 5251, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_156 :
    b6r1_02ba_evBoxOk 6 ⟨5251, 5255, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_157 :
    b6r1_02ba_evBoxOk 6 ⟨5255, 5259, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_158 :
    b6r1_02ba_evBoxOk 6 ⟨5259, 5263, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_159 :
    b6r1_02ba_evBoxOk 6 ⟨5263, 5267, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_160 :
    b6r1_02ba_evBoxOk 6 ⟨5267, 5271, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_161 :
    b6r1_02ba_evBoxOk 6 ⟨5271, 5275, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_162 :
    b6r1_02ba_evBoxOk 6 ⟨5275, 5279, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_163 :
    b6r1_02ba_evBoxOk 6 ⟨5279, 5283, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_164 :
    b6r1_02ba_evBoxOk 6 ⟨5283, 5287, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_165 :
    b6r1_02ba_evBoxOk 6 ⟨5287, 5291, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_166 :
    b6r1_02ba_evBoxOk 6 ⟨5291, 5295, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_167 :
    b6r1_02ba_evBoxOk 6 ⟨5295, 5299, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_168 :
    b6r1_02ba_evBoxOk 6 ⟨5299, 5303, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_169 :
    b6r1_02ba_evBoxOk 6 ⟨5303, 5307, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_170 :
    b6r1_02ba_evBoxOk 6 ⟨5307, 5311, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_171 :
    b6r1_02ba_evBoxOk 6 ⟨5311, 5315, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_172 :
    b6r1_02ba_evBoxOk 6 ⟨5315, 5319, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_173 :
    b6r1_02ba_evBoxOk 6 ⟨5319, 5323, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_174 :
    b6r1_02ba_evBoxOk 6 ⟨5323, 5327, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_175 :
    b6r1_02ba_evBoxOk 6 ⟨5327, 5331, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_176 :
    b6r1_02ba_evBoxOk 6 ⟨5331, 5335, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_177 :
    b6r1_02ba_evBoxOk 6 ⟨5335, 5339, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_178 :
    b6r1_02ba_evBoxOk 6 ⟨5339, 5343, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_179 :
    b6r1_02ba_evBoxOk 6 ⟨5343, 5347, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_180 :
    b6r1_02ba_evBoxOk 6 ⟨5347, 5351, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_181 :
    b6r1_02ba_evBoxOk 6 ⟨5351, 5359, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_182 :
    b6r1_02ba_evBoxOk 6 ⟨5359, 5367, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_183 :
    b6r1_02ba_evBoxOk 6 ⟨5367, 5375, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_184 :
    b6r1_02ba_evBoxOk 6 ⟨5375, 5383, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_185 :
    b6r1_02ba_evBoxOk 6 ⟨5383, 5391, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_186 :
    b6r1_02ba_evBoxOk 6 ⟨5391, 5399, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_187 :
    b6r1_02ba_evBoxOk 6 ⟨5399, 5407, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_188 :
    b6r1_02ba_evBoxOk 6 ⟨5407, 5415, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_189 :
    b6r1_02ba_evBoxOk 6 ⟨5415, 5423, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_190 :
    b6r1_02ba_evBoxOk 6 ⟨5423, 5431, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_191 :
    b6r1_02ba_evBoxOk 6 ⟨5431, 5439, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_192 :
    b6r1_02ba_evBoxOk 6 ⟨5439, 5447, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_193 :
    b6r1_02ba_evBoxOk 6 ⟨5447, 5455, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_194 :
    b6r1_02ba_evBoxOk 6 ⟨5455, 5463, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_195 :
    b6r1_02ba_evBoxOk 6 ⟨5463, 5471, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_196 :
    b6r1_02ba_evBoxOk 6 ⟨5471, 5479, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_197 :
    b6r1_02ba_evBoxOk 6 ⟨5479, 5487, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_198 :
    b6r1_02ba_evBoxOk 6 ⟨5487, 5495, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_199 :
    b6r1_02ba_evBoxOk 6 ⟨5495, 5503, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_200 :
    b6r1_02ba_evBoxOk 6 ⟨5503, 5519, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_201 :
    b6r1_02ba_evBoxOk 6 ⟨5519, 5535, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_202 :
    b6r1_02ba_evBoxOk 6 ⟨5535, 5551, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_203 :
    b6r1_02ba_evBoxOk 6 ⟨5551, 5567, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_204 :
    b6r1_02ba_evBoxOk 6 ⟨5567, 5583, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_205 :
    b6r1_02ba_evBoxOk 6 ⟨5583, 5599, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_206 :
    b6r1_02ba_evBoxOk 6 ⟨5599, 5615, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_207 :
    b6r1_02ba_evBoxOk 6 ⟨5615, 5631, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_208 :
    b6r1_02ba_evBoxOk 6 ⟨5631, 5647, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_209 :
    b6r1_02ba_evBoxOk 6 ⟨5647, 5663, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_210 :
    b6r1_02ba_evBoxOk 6 ⟨5663, 5679, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_211 :
    b6r1_02ba_evBoxOk 6 ⟨5679, 5695, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_212 :
    b6r1_02ba_evBoxOk 6 ⟨5695, 5711, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_213 :
    b6r1_02ba_evBoxOk 6 ⟨5711, 5727, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_214 :
    b6r1_02ba_evBoxOk 6 ⟨5727, 5743, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_215 :
    b6r1_02ba_evBoxOk 6 ⟨5743, 5759, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_216 :
    b6r1_02ba_evBoxOk 6 ⟨5759, 5775, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_217 :
    b6r1_02ba_evBoxOk 6 ⟨5775, 5791, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_218 :
    b6r1_02ba_evBoxOk 6 ⟨5791, 5807, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_219 :
    b6r1_02ba_evBoxOk 6 ⟨5807, 5823, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_220 :
    b6r1_02ba_evBoxOk 6 ⟨5823, 5839, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_221 :
    b6r1_02ba_evBoxOk 6 ⟨5839, 5855, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_222 :
    b6r1_02ba_evBoxOk 6 ⟨5855, 5871, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_223 :
    b6r1_02ba_evBoxOk 6 ⟨5871, 5887, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_224 :
    b6r1_02ba_evBoxOk 6 ⟨5887, 5903, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_225 :
    b6r1_02ba_evBoxOk 6 ⟨5903, 5919, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_226 :
    b6r1_02ba_evBoxOk 6 ⟨5919, 5935, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_227 :
    b6r1_02ba_evBoxOk 6 ⟨5935, 5951, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_228 :
    b6r1_02ba_evBoxOk 6 ⟨5951, 5967, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_229 :
    b6r1_02ba_evBoxOk 6 ⟨5967, 5983, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_230 :
    b6r1_02ba_evBoxOk 6 ⟨5983, 5999, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_231 :
    b6r1_02ba_evBoxOk 6 ⟨5999, 6015, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_232 :
    b6r1_02ba_evBoxOk 6 ⟨6015, 6031, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_233 :
    b6r1_02ba_evBoxOk 6 ⟨6031, 6047, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_234 :
    b6r1_02ba_evBoxOk 6 ⟨6047, 6063, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_235 :
    b6r1_02ba_evBoxOk 6 ⟨6063, 6079, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_236 :
    b6r1_02ba_evBoxOk 6 ⟨6079, 6095, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_237 :
    b6r1_02ba_evBoxOk 6 ⟨6095, 6111, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_238 :
    b6r1_02ba_evBoxOk 6 ⟨6111, 6127, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_239 :
    b6r1_02ba_evBoxOk 6 ⟨6127, 6143, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_240 :
    b6r1_02ba_evBoxOk 6 ⟨6143, 6159, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_241 :
    b6r1_02ba_evBoxOk 6 ⟨6159, 6175, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_242 :
    b6r1_02ba_evBoxOk 6 ⟨6175, 6191, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_243 :
    b6r1_02ba_evBoxOk 6 ⟨6191, 6207, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_244 :
    b6r1_02ba_evBoxOk 6 ⟨6207, 6223, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_245 :
    b6r1_02ba_evBoxOk 6 ⟨6223, 6239, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_246 :
    b6r1_02ba_evBoxOk 6 ⟨6239, 6255, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_247 :
    b6r1_02ba_evBoxOk 6 ⟨6255, 6271, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_248 :
    b6r1_02ba_evBoxOk 6 ⟨6271, 6287, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_249 :
    b6r1_02ba_evBoxOk 6 ⟨6287, 6303, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_250 :
    b6r1_02ba_evBoxOk 6 ⟨6303, 6319, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_251 :
    b6r1_02ba_evBoxOk 6 ⟨6319, 6335, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_252 :
    b6r1_02ba_evBoxOk 6 ⟨6335, 6351, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_253 :
    b6r1_02ba_evBoxOk 6 ⟨6351, 6367, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_254 :
    b6r1_02ba_evBoxOk 6 ⟨6367, 6383, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_255 :
    b6r1_02ba_evBoxOk 6 ⟨6383, 6399, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_256 :
    b6r1_02ba_evBoxOk 6 ⟨6399, 6415, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_257 :
    b6r1_02ba_evBoxOk 6 ⟨6415, 6431, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_258 :
    b6r1_02ba_evBoxOk 6 ⟨6431, 6447, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_259 :
    b6r1_02ba_evBoxOk 6 ⟨6447, 6463, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_260 :
    b6r1_02ba_evBoxOk 6 ⟨6463, 6495, 512, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_261 :
    b6r1_02ba_evBoxOk 6 ⟨6495, 6527, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_262 :
    b6r1_02ba_evBoxOk 6 ⟨6527, 6559, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_263 :
    b6r1_02ba_evBoxOk 6 ⟨6559, 6591, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_264 :
    b6r1_02ba_evBoxOk 6 ⟨6591, 6623, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_265 :
    b6r1_02ba_evBoxOk 6 ⟨6623, 6655, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_266 :
    b6r1_02ba_evBoxOk 6 ⟨6655, 6687, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_267 :
    b6r1_02ba_evBoxOk 6 ⟨6687, 6719, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_268 :
    b6r1_02ba_evBoxOk 6 ⟨6719, 6751, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_269 :
    b6r1_02ba_evBoxOk 6 ⟨6751, 6783, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_270 :
    b6r1_02ba_evBoxOk 6 ⟨6783, 6815, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_271 :
    b6r1_02ba_evBoxOk 6 ⟨6815, 6847, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_272 :
    b6r1_02ba_evBoxOk 6 ⟨6847, 6879, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_273 :
    b6r1_02ba_evBoxOk 6 ⟨6879, 6911, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_274 :
    b6r1_02ba_evBoxOk 6 ⟨6911, 6943, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_275 :
    b6r1_02ba_evBoxOk 6 ⟨6943, 6975, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_276 :
    b6r1_02ba_evBoxOk 6 ⟨6975, 7007, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_277 :
    b6r1_02ba_evBoxOk 6 ⟨7007, 7039, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_278 :
    b6r1_02ba_evBoxOk 6 ⟨7039, 7071, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_279 :
    b6r1_02ba_evBoxOk 6 ⟨7071, 7135, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_280 :
    b6r1_02ba_evBoxOk 6 ⟨7135, 7199, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_281 :
    b6r1_02ba_evBoxOk 6 ⟨7199, 7263, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_282 :
    b6r1_02ba_evBoxOk 6 ⟨7263, 7327, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_283 :
    b6r1_02ba_evBoxOk 6 ⟨7327, 7391, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_284 :
    b6r1_02ba_evBoxOk 6 ⟨7391, 7455, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_285 :
    b6r1_02ba_evBoxOk 6 ⟨7455, 7519, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_286 :
    b6r1_02ba_evBoxOk 6 ⟨7519, 7583, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_287 :
    b6r1_02ba_evBoxOk 6 ⟨7583, 7647, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_288 :
    b6r1_02ba_evBoxOk 6 ⟨7647, 7711, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_289 :
    b6r1_02ba_evBoxOk 6 ⟨7711, 7775, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_290 :
    b6r1_02ba_evBoxOk 6 ⟨7775, 7839, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_291 :
    b6r1_02ba_evBoxOk 6 ⟨7839, 7903, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_292 :
    b6r1_02ba_evBoxOk 6 ⟨7903, 7967, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_293 :
    b6r1_02ba_evBoxOk 6 ⟨7967, 8031, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_294 :
    b6r1_02ba_evBoxOk 6 ⟨8031, 8159, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_295 :
    b6r1_02ba_evBoxOk 6 ⟨8159, 8287, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_296 :
    b6r1_02ba_evBoxOk 6 ⟨8287, 8415, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_297 :
    b6r1_02ba_evBoxOk 6 ⟨8415, 8543, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_298 :
    b6r1_02ba_evBoxOk 6 ⟨8543, 8671, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_299 :
    b6r1_02ba_evBoxOk 6 ⟨8671, 8799, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_300 :
    b6r1_02ba_evBoxOk 6 ⟨8799, 8927, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_301 :
    b6r1_02ba_evBoxOk 6 ⟨8927, 9055, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_302 :
    b6r1_02ba_evBoxOk 6 ⟨9055, 9183, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_303 :
    b6r1_02ba_evBoxOk 6 ⟨9183, 9311, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_304 :
    b6r1_02ba_evBoxOk 6 ⟨9311, 9439, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_305 :
    b6r1_02ba_evBoxOk 6 ⟨9439, 9567, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_306 :
    b6r1_02ba_evBoxOk 6 ⟨9567, 9695, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_307 :
    b6r1_02ba_evBoxOk 6 ⟨9695, 9823, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_308 :
    b6r1_02ba_evBoxOk 6 ⟨9823, 9951, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_309 :
    b6r1_02ba_evBoxOk 6 ⟨9951, 10207, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_310 :
    b6r1_02ba_evBoxOk 6 ⟨10207, 10463, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_311 :
    b6r1_02ba_evBoxOk 6 ⟨10463, 10719, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_312 :
    b6r1_02ba_evBoxOk 6 ⟨10719, 10975, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_313 :
    b6r1_02ba_evBoxOk 6 ⟨10975, 11231, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_314 :
    b6r1_02ba_evBoxOk 6 ⟨11231, 11487, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_315 :
    b6r1_02ba_evBoxOk 6 ⟨11487, 11743, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_316 :
    b6r1_02ba_evBoxOk 6 ⟨11743, 11999, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_317 :
    b6r1_02ba_evBoxOk 6 ⟨11999, 12255, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_318 :
    b6r1_02ba_evBoxOk 6 ⟨12255, 12511, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_319 :
    b6r1_02ba_evBoxOk 6 ⟨12511, 12767, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_320 :
    b6r1_02ba_evBoxOk 6 ⟨12767, 13023, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_321 :
    b6r1_02ba_evBoxOk 6 ⟨13023, 13279, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_322 :
    b6r1_02ba_evBoxOk 6 ⟨13279, 13535, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_323 :
    b6r1_02ba_evBoxOk 6 ⟨13535, 13791, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_324 :
    b6r1_02ba_evBoxOk 6 ⟨13791, 14047, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_325 :
    b6r1_02ba_evBoxOk 6 ⟨14047, 14559, 512, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_326 :
    b6r1_02ba_evBoxOk 6 ⟨14559, 15071, 512, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_327 :
    b6r1_02ba_evBoxOk 6 ⟨15071, 15583, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_328 :
    b6r1_02ba_evBoxOk 6 ⟨15583, 16095, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_329 :
    b6r1_02ba_evBoxOk 6 ⟨16095, 16607, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_330 :
    b6r1_02ba_evBoxOk 6 ⟨16607, 17119, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_331 :
    b6r1_02ba_evBoxOk 6 ⟨17119, 17631, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_332 :
    b6r1_02ba_evBoxOk 6 ⟨17631, 18143, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_333 :
    b6r1_02ba_evBoxOk 6 ⟨18143, 18655, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_334 :
    b6r1_02ba_evBoxOk 6 ⟨18655, 19167, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_335 :
    b6r1_02ba_evBoxOk 6 ⟨19167, 19679, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_336 :
    b6r1_02ba_evBoxOk 6 ⟨19679, 20191, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_337 :
    b6r1_02ba_evBoxOk 6 ⟨20191, 20703, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_338 :
    b6r1_02ba_evBoxOk 6 ⟨20703, 21215, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_339 :
    b6r1_02ba_evBoxOk 6 ⟨21215, 21727, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_340 :
    b6r1_02ba_evBoxOk 6 ⟨21727, 22239, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_341 :
    b6r1_02ba_evBoxOk 6 ⟨22239, 22751, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_342 :
    b6r1_02ba_evBoxOk 6 ⟨22751, 23775, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_343 :
    b6r1_02ba_evBoxOk 6 ⟨23775, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      4199 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      7 1 (b6r1_02ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_59 <|
  hr
private theorem b6r1_02ba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      4803 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      4199 512 (b6r1_02ba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_119 <|
  hr
private theorem b6r1_02ba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      5347 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      4803 512 (b6r1_02ba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_179 <|
  hr
private theorem b6r1_02ba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      6143 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      5347 512 (b6r1_02ba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_239 <|
  hr
private theorem b6r1_02ba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      8799 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      6143 512 (b6r1_02ba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_299 <|
  hr
private theorem b6r1_02ba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      8799 512 b6r1_02ba_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02ba_ev6_343 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r1_02ba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02ba_m11 b6r1_02ba_m12 b6r1_02ba_m22
      b6r1_02ba_m11Col b6r1_02ba_m12Col b6r1_02ba_m22Col
      b6r1_02ba_hsI b6r1_02ba_hσI b6r1_02ba_heI
      6 48 1
      7 1 b6r1_02ba_ev6_boxes = true :=
  b6r1_02ba_ev6_ok_s0 <|
  b6r1_02ba_ev6_ok_s1 <|
  b6r1_02ba_ev6_ok_s2 <|
  b6r1_02ba_ev6_ok_s3 <|
  b6r1_02ba_ev6_ok_s4 <|
  b6r1_02ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
