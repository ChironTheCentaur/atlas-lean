/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbaCore

/-!
# Mixed Even Chunk 3 for `[0.518225,0.518312]x[1.39725,1.3975]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r1_03bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03bbba_ev6_0 :
    b6r1_03bbba_evBoxOk 6 ⟨3584, 3585, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_1 :
    b6r1_03bbba_evBoxOk 6 ⟨3585, 3587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_2 :
    b6r1_03bbba_evBoxOk 6 ⟨3587, 3589, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_3 :
    b6r1_03bbba_evBoxOk 6 ⟨3589, 3591, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_4 :
    b6r1_03bbba_evBoxOk 6 ⟨3591, 3592, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_5 :
    b6r1_03bbba_evBoxOk 6 ⟨3592, 3593, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_6 :
    b6r1_03bbba_evBoxOk 6 ⟨3593, 3594, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_7 :
    b6r1_03bbba_evBoxOk 6 ⟨3594, 3595, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_8 :
    b6r1_03bbba_evBoxOk 6 ⟨3595, 3597, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_9 :
    b6r1_03bbba_evBoxOk 6 ⟨3597, 3599, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_10 :
    b6r1_03bbba_evBoxOk 6 ⟨3599, 3601, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_11 :
    b6r1_03bbba_evBoxOk 6 ⟨3601, 3603, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_12 :
    b6r1_03bbba_evBoxOk 6 ⟨3603, 3607, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_13 :
    b6r1_03bbba_evBoxOk 6 ⟨3607, 3611, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_14 :
    b6r1_03bbba_evBoxOk 6 ⟨3611, 3615, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_15 :
    b6r1_03bbba_evBoxOk 6 ⟨3615, 3619, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_16 :
    b6r1_03bbba_evBoxOk 6 ⟨3619, 3623, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_17 :
    b6r1_03bbba_evBoxOk 6 ⟨3623, 3631, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_18 :
    b6r1_03bbba_evBoxOk 6 ⟨3631, 3639, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_19 :
    b6r1_03bbba_evBoxOk 6 ⟨3639, 3647, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_20 :
    b6r1_03bbba_evBoxOk 6 ⟨3647, 3655, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_21 :
    b6r1_03bbba_evBoxOk 6 ⟨3655, 3663, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_22 :
    b6r1_03bbba_evBoxOk 6 ⟨3663, 3671, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_23 :
    b6r1_03bbba_evBoxOk 6 ⟨3671, 3679, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_24 :
    b6r1_03bbba_evBoxOk 6 ⟨3679, 3687, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_25 :
    b6r1_03bbba_evBoxOk 6 ⟨3687, 3703, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_26 :
    b6r1_03bbba_evBoxOk 6 ⟨3703, 3719, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_27 :
    b6r1_03bbba_evBoxOk 6 ⟨3719, 3735, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_28 :
    b6r1_03bbba_evBoxOk 6 ⟨3735, 3751, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_29 :
    b6r1_03bbba_evBoxOk 6 ⟨3751, 3767, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_30 :
    b6r1_03bbba_evBoxOk 6 ⟨3767, 3783, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_31 :
    b6r1_03bbba_evBoxOk 6 ⟨3783, 3799, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_32 :
    b6r1_03bbba_evBoxOk 6 ⟨3799, 3815, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_33 :
    b6r1_03bbba_evBoxOk 6 ⟨3815, 3831, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_34 :
    b6r1_03bbba_evBoxOk 6 ⟨3831, 3847, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_35 :
    b6r1_03bbba_evBoxOk 6 ⟨3847, 3863, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_36 :
    b6r1_03bbba_evBoxOk 6 ⟨3863, 3879, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_37 :
    b6r1_03bbba_evBoxOk 6 ⟨3879, 3895, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_38 :
    b6r1_03bbba_evBoxOk 6 ⟨3895, 3911, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_39 :
    b6r1_03bbba_evBoxOk 6 ⟨3911, 3927, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_40 :
    b6r1_03bbba_evBoxOk 6 ⟨3927, 3943, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_41 :
    b6r1_03bbba_evBoxOk 6 ⟨3943, 3959, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_42 :
    b6r1_03bbba_evBoxOk 6 ⟨3959, 3975, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_43 :
    b6r1_03bbba_evBoxOk 6 ⟨3975, 3991, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_44 :
    b6r1_03bbba_evBoxOk 6 ⟨3991, 4007, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_45 :
    b6r1_03bbba_evBoxOk 6 ⟨4007, 4023, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_46 :
    b6r1_03bbba_evBoxOk 6 ⟨4023, 4039, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_47 :
    b6r1_03bbba_evBoxOk 6 ⟨4039, 4055, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_48 :
    b6r1_03bbba_evBoxOk 6 ⟨4055, 4071, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_49 :
    b6r1_03bbba_evBoxOk 6 ⟨4071, 4087, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_50 :
    b6r1_03bbba_evBoxOk 6 ⟨4087, 4103, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_51 :
    b6r1_03bbba_evBoxOk 6 ⟨4103, 4119, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_52 :
    b6r1_03bbba_evBoxOk 6 ⟨4119, 4135, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_53 :
    b6r1_03bbba_evBoxOk 6 ⟨4135, 4151, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_54 :
    b6r1_03bbba_evBoxOk 6 ⟨4151, 4159, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_55 :
    b6r1_03bbba_evBoxOk 6 ⟨4159, 4167, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_56 :
    b6r1_03bbba_evBoxOk 6 ⟨4167, 4175, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_57 :
    b6r1_03bbba_evBoxOk 6 ⟨4175, 4183, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_58 :
    b6r1_03bbba_evBoxOk 6 ⟨4183, 4191, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_59 :
    b6r1_03bbba_evBoxOk 6 ⟨4191, 4199, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_60 :
    b6r1_03bbba_evBoxOk 6 ⟨4199, 4207, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_61 :
    b6r1_03bbba_evBoxOk 6 ⟨4207, 4215, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_62 :
    b6r1_03bbba_evBoxOk 6 ⟨4215, 4223, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_63 :
    b6r1_03bbba_evBoxOk 6 ⟨4223, 4231, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_64 :
    b6r1_03bbba_evBoxOk 6 ⟨4231, 4239, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_65 :
    b6r1_03bbba_evBoxOk 6 ⟨4239, 4247, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_66 :
    b6r1_03bbba_evBoxOk 6 ⟨4247, 4255, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_67 :
    b6r1_03bbba_evBoxOk 6 ⟨4255, 4263, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_68 :
    b6r1_03bbba_evBoxOk 6 ⟨4263, 4271, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_69 :
    b6r1_03bbba_evBoxOk 6 ⟨4271, 4279, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_70 :
    b6r1_03bbba_evBoxOk 6 ⟨4279, 4287, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_71 :
    b6r1_03bbba_evBoxOk 6 ⟨4287, 4295, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_72 :
    b6r1_03bbba_evBoxOk 6 ⟨4295, 4303, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_73 :
    b6r1_03bbba_evBoxOk 6 ⟨4303, 4311, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_74 :
    b6r1_03bbba_evBoxOk 6 ⟨4311, 4315, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_75 :
    b6r1_03bbba_evBoxOk 6 ⟨4315, 4319, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_76 :
    b6r1_03bbba_evBoxOk 6 ⟨4319, 4323, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_77 :
    b6r1_03bbba_evBoxOk 6 ⟨4323, 4327, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_78 :
    b6r1_03bbba_evBoxOk 6 ⟨4327, 4331, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_79 :
    b6r1_03bbba_evBoxOk 6 ⟨4331, 4335, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_80 :
    b6r1_03bbba_evBoxOk 6 ⟨4335, 4339, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_81 :
    b6r1_03bbba_evBoxOk 6 ⟨4339, 4343, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_82 :
    b6r1_03bbba_evBoxOk 6 ⟨4343, 4347, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_83 :
    b6r1_03bbba_evBoxOk 6 ⟨4347, 4351, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_84 :
    b6r1_03bbba_evBoxOk 6 ⟨4351, 4355, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_85 :
    b6r1_03bbba_evBoxOk 6 ⟨4355, 4359, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_86 :
    b6r1_03bbba_evBoxOk 6 ⟨4359, 4363, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_87 :
    b6r1_03bbba_evBoxOk 6 ⟨4363, 4367, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_88 :
    b6r1_03bbba_evBoxOk 6 ⟨4367, 4375, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_89 :
    b6r1_03bbba_evBoxOk 6 ⟨4375, 4383, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_90 :
    b6r1_03bbba_evBoxOk 6 ⟨4383, 4391, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_91 :
    b6r1_03bbba_evBoxOk 6 ⟨4391, 4399, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_92 :
    b6r1_03bbba_evBoxOk 6 ⟨4399, 4407, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_93 :
    b6r1_03bbba_evBoxOk 6 ⟨4407, 4415, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_94 :
    b6r1_03bbba_evBoxOk 6 ⟨4415, 4423, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_95 :
    b6r1_03bbba_evBoxOk 6 ⟨4423, 4431, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_96 :
    b6r1_03bbba_evBoxOk 6 ⟨4431, 4439, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_97 :
    b6r1_03bbba_evBoxOk 6 ⟨4439, 4447, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_98 :
    b6r1_03bbba_evBoxOk 6 ⟨4447, 4455, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_99 :
    b6r1_03bbba_evBoxOk 6 ⟨4455, 4463, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_100 :
    b6r1_03bbba_evBoxOk 6 ⟨4463, 4471, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_101 :
    b6r1_03bbba_evBoxOk 6 ⟨4471, 4479, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_102 :
    b6r1_03bbba_evBoxOk 6 ⟨4479, 4487, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_103 :
    b6r1_03bbba_evBoxOk 6 ⟨4487, 4503, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_104 :
    b6r1_03bbba_evBoxOk 6 ⟨4503, 4519, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_105 :
    b6r1_03bbba_evBoxOk 6 ⟨4519, 4535, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_106 :
    b6r1_03bbba_evBoxOk 6 ⟨4535, 4551, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_107 :
    b6r1_03bbba_evBoxOk 6 ⟨4551, 4567, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_108 :
    b6r1_03bbba_evBoxOk 6 ⟨4567, 4583, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_109 :
    b6r1_03bbba_evBoxOk 6 ⟨4583, 4599, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_110 :
    b6r1_03bbba_evBoxOk 6 ⟨4599, 4615, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_111 :
    b6r1_03bbba_evBoxOk 6 ⟨4615, 4631, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_112 :
    b6r1_03bbba_evBoxOk 6 ⟨4631, 4647, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_113 :
    b6r1_03bbba_evBoxOk 6 ⟨4647, 4663, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_114 :
    b6r1_03bbba_evBoxOk 6 ⟨4663, 4679, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_115 :
    b6r1_03bbba_evBoxOk 6 ⟨4679, 4695, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_116 :
    b6r1_03bbba_evBoxOk 6 ⟨4695, 4711, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_117 :
    b6r1_03bbba_evBoxOk 6 ⟨4711, 4727, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_118 :
    b6r1_03bbba_evBoxOk 6 ⟨4727, 4743, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_119 :
    b6r1_03bbba_evBoxOk 6 ⟨4743, 4759, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_120 :
    b6r1_03bbba_evBoxOk 6 ⟨4759, 4775, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_121 :
    b6r1_03bbba_evBoxOk 6 ⟨4775, 4791, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_122 :
    b6r1_03bbba_evBoxOk 6 ⟨4791, 4807, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_123 :
    b6r1_03bbba_evBoxOk 6 ⟨4807, 4823, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_124 :
    b6r1_03bbba_evBoxOk 6 ⟨4823, 4839, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_125 :
    b6r1_03bbba_evBoxOk 6 ⟨4839, 4855, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_126 :
    b6r1_03bbba_evBoxOk 6 ⟨4855, 4871, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_127 :
    b6r1_03bbba_evBoxOk 6 ⟨4871, 4887, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_128 :
    b6r1_03bbba_evBoxOk 6 ⟨4887, 4903, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_129 :
    b6r1_03bbba_evBoxOk 6 ⟨4903, 4919, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_130 :
    b6r1_03bbba_evBoxOk 6 ⟨4919, 4935, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_131 :
    b6r1_03bbba_evBoxOk 6 ⟨4935, 4951, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_132 :
    b6r1_03bbba_evBoxOk 6 ⟨4951, 4967, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_133 :
    b6r1_03bbba_evBoxOk 6 ⟨4967, 4983, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_134 :
    b6r1_03bbba_evBoxOk 6 ⟨4983, 4999, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_135 :
    b6r1_03bbba_evBoxOk 6 ⟨4999, 5015, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_136 :
    b6r1_03bbba_evBoxOk 6 ⟨5015, 5031, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_137 :
    b6r1_03bbba_evBoxOk 6 ⟨5031, 5047, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_138 :
    b6r1_03bbba_evBoxOk 6 ⟨5047, 5063, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_139 :
    b6r1_03bbba_evBoxOk 6 ⟨5063, 5079, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_140 :
    b6r1_03bbba_evBoxOk 6 ⟨5079, 5095, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_141 :
    b6r1_03bbba_evBoxOk 6 ⟨5095, 5111, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_142 :
    b6r1_03bbba_evBoxOk 6 ⟨5111, 5127, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_143 :
    b6r1_03bbba_evBoxOk 6 ⟨5127, 5135, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_144 :
    b6r1_03bbba_evBoxOk 6 ⟨5135, 5143, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_145 :
    b6r1_03bbba_evBoxOk 6 ⟨5143, 5151, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_146 :
    b6r1_03bbba_evBoxOk 6 ⟨5151, 5159, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_147 :
    b6r1_03bbba_evBoxOk 6 ⟨5159, 5167, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_148 :
    b6r1_03bbba_evBoxOk 6 ⟨5167, 5175, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_149 :
    b6r1_03bbba_evBoxOk 6 ⟨5175, 5183, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_150 :
    b6r1_03bbba_evBoxOk 6 ⟨5183, 5191, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_151 :
    b6r1_03bbba_evBoxOk 6 ⟨5191, 5199, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_152 :
    b6r1_03bbba_evBoxOk 6 ⟨5199, 5207, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_153 :
    b6r1_03bbba_evBoxOk 6 ⟨5207, 5215, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_154 :
    b6r1_03bbba_evBoxOk 6 ⟨5215, 5223, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_155 :
    b6r1_03bbba_evBoxOk 6 ⟨5223, 5231, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_156 :
    b6r1_03bbba_evBoxOk 6 ⟨5231, 5239, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_157 :
    b6r1_03bbba_evBoxOk 6 ⟨5239, 5247, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_158 :
    b6r1_03bbba_evBoxOk 6 ⟨5247, 5251, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_159 :
    b6r1_03bbba_evBoxOk 6 ⟨5251, 5255, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_160 :
    b6r1_03bbba_evBoxOk 6 ⟨5255, 5259, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_161 :
    b6r1_03bbba_evBoxOk 6 ⟨5259, 5263, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_162 :
    b6r1_03bbba_evBoxOk 6 ⟨5263, 5267, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_163 :
    b6r1_03bbba_evBoxOk 6 ⟨5267, 5271, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_164 :
    b6r1_03bbba_evBoxOk 6 ⟨5271, 5275, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_165 :
    b6r1_03bbba_evBoxOk 6 ⟨5275, 5279, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_166 :
    b6r1_03bbba_evBoxOk 6 ⟨5279, 5283, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_167 :
    b6r1_03bbba_evBoxOk 6 ⟨5283, 5287, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_168 :
    b6r1_03bbba_evBoxOk 6 ⟨5287, 5291, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_169 :
    b6r1_03bbba_evBoxOk 6 ⟨5291, 5295, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_170 :
    b6r1_03bbba_evBoxOk 6 ⟨5295, 5299, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_171 :
    b6r1_03bbba_evBoxOk 6 ⟨5299, 5303, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_172 :
    b6r1_03bbba_evBoxOk 6 ⟨5303, 5307, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_173 :
    b6r1_03bbba_evBoxOk 6 ⟨5307, 5311, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_174 :
    b6r1_03bbba_evBoxOk 6 ⟨5311, 5315, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_175 :
    b6r1_03bbba_evBoxOk 6 ⟨5315, 5319, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_176 :
    b6r1_03bbba_evBoxOk 6 ⟨5319, 5323, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_177 :
    b6r1_03bbba_evBoxOk 6 ⟨5323, 5327, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_178 :
    b6r1_03bbba_evBoxOk 6 ⟨5327, 5331, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_179 :
    b6r1_03bbba_evBoxOk 6 ⟨5331, 5335, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_180 :
    b6r1_03bbba_evBoxOk 6 ⟨5335, 5339, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_181 :
    b6r1_03bbba_evBoxOk 6 ⟨5339, 5343, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_182 :
    b6r1_03bbba_evBoxOk 6 ⟨5343, 5347, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_183 :
    b6r1_03bbba_evBoxOk 6 ⟨5347, 5351, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_184 :
    b6r1_03bbba_evBoxOk 6 ⟨5351, 5355, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_185 :
    b6r1_03bbba_evBoxOk 6 ⟨5355, 5359, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_186 :
    b6r1_03bbba_evBoxOk 6 ⟨5359, 5367, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_187 :
    b6r1_03bbba_evBoxOk 6 ⟨5367, 5375, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_188 :
    b6r1_03bbba_evBoxOk 6 ⟨5375, 5383, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_189 :
    b6r1_03bbba_evBoxOk 6 ⟨5383, 5391, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_190 :
    b6r1_03bbba_evBoxOk 6 ⟨5391, 5399, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_191 :
    b6r1_03bbba_evBoxOk 6 ⟨5399, 5407, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_192 :
    b6r1_03bbba_evBoxOk 6 ⟨5407, 5415, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_193 :
    b6r1_03bbba_evBoxOk 6 ⟨5415, 5423, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_194 :
    b6r1_03bbba_evBoxOk 6 ⟨5423, 5431, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_195 :
    b6r1_03bbba_evBoxOk 6 ⟨5431, 5439, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_196 :
    b6r1_03bbba_evBoxOk 6 ⟨5439, 5447, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_197 :
    b6r1_03bbba_evBoxOk 6 ⟨5447, 5455, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_198 :
    b6r1_03bbba_evBoxOk 6 ⟨5455, 5463, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_199 :
    b6r1_03bbba_evBoxOk 6 ⟨5463, 5471, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_200 :
    b6r1_03bbba_evBoxOk 6 ⟨5471, 5479, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_201 :
    b6r1_03bbba_evBoxOk 6 ⟨5479, 5487, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_202 :
    b6r1_03bbba_evBoxOk 6 ⟨5487, 5495, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_203 :
    b6r1_03bbba_evBoxOk 6 ⟨5495, 5503, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_204 :
    b6r1_03bbba_evBoxOk 6 ⟨5503, 5519, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_205 :
    b6r1_03bbba_evBoxOk 6 ⟨5519, 5535, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_206 :
    b6r1_03bbba_evBoxOk 6 ⟨5535, 5551, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_207 :
    b6r1_03bbba_evBoxOk 6 ⟨5551, 5567, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_208 :
    b6r1_03bbba_evBoxOk 6 ⟨5567, 5583, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_209 :
    b6r1_03bbba_evBoxOk 6 ⟨5583, 5599, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_210 :
    b6r1_03bbba_evBoxOk 6 ⟨5599, 5615, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_211 :
    b6r1_03bbba_evBoxOk 6 ⟨5615, 5631, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_212 :
    b6r1_03bbba_evBoxOk 6 ⟨5631, 5647, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_213 :
    b6r1_03bbba_evBoxOk 6 ⟨5647, 5663, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_214 :
    b6r1_03bbba_evBoxOk 6 ⟨5663, 5679, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_215 :
    b6r1_03bbba_evBoxOk 6 ⟨5679, 5695, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_216 :
    b6r1_03bbba_evBoxOk 6 ⟨5695, 5711, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_217 :
    b6r1_03bbba_evBoxOk 6 ⟨5711, 5727, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_218 :
    b6r1_03bbba_evBoxOk 6 ⟨5727, 5743, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_219 :
    b6r1_03bbba_evBoxOk 6 ⟨5743, 5759, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_220 :
    b6r1_03bbba_evBoxOk 6 ⟨5759, 5775, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_221 :
    b6r1_03bbba_evBoxOk 6 ⟨5775, 5791, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_222 :
    b6r1_03bbba_evBoxOk 6 ⟨5791, 5807, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_223 :
    b6r1_03bbba_evBoxOk 6 ⟨5807, 5823, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_224 :
    b6r1_03bbba_evBoxOk 6 ⟨5823, 5839, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_225 :
    b6r1_03bbba_evBoxOk 6 ⟨5839, 5855, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_226 :
    b6r1_03bbba_evBoxOk 6 ⟨5855, 5871, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_227 :
    b6r1_03bbba_evBoxOk 6 ⟨5871, 5887, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_228 :
    b6r1_03bbba_evBoxOk 6 ⟨5887, 5903, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_229 :
    b6r1_03bbba_evBoxOk 6 ⟨5903, 5919, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_230 :
    b6r1_03bbba_evBoxOk 6 ⟨5919, 5935, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_231 :
    b6r1_03bbba_evBoxOk 6 ⟨5935, 5951, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_232 :
    b6r1_03bbba_evBoxOk 6 ⟨5951, 5967, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_233 :
    b6r1_03bbba_evBoxOk 6 ⟨5967, 5983, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_234 :
    b6r1_03bbba_evBoxOk 6 ⟨5983, 5999, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_235 :
    b6r1_03bbba_evBoxOk 6 ⟨5999, 6015, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_236 :
    b6r1_03bbba_evBoxOk 6 ⟨6015, 6031, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_237 :
    b6r1_03bbba_evBoxOk 6 ⟨6031, 6047, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_238 :
    b6r1_03bbba_evBoxOk 6 ⟨6047, 6063, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_239 :
    b6r1_03bbba_evBoxOk 6 ⟨6063, 6079, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_240 :
    b6r1_03bbba_evBoxOk 6 ⟨6079, 6095, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_241 :
    b6r1_03bbba_evBoxOk 6 ⟨6095, 6111, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_242 :
    b6r1_03bbba_evBoxOk 6 ⟨6111, 6127, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_243 :
    b6r1_03bbba_evBoxOk 6 ⟨6127, 6143, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_244 :
    b6r1_03bbba_evBoxOk 6 ⟨6143, 6159, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_245 :
    b6r1_03bbba_evBoxOk 6 ⟨6159, 6175, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_246 :
    b6r1_03bbba_evBoxOk 6 ⟨6175, 6191, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_247 :
    b6r1_03bbba_evBoxOk 6 ⟨6191, 6207, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_248 :
    b6r1_03bbba_evBoxOk 6 ⟨6207, 6223, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_249 :
    b6r1_03bbba_evBoxOk 6 ⟨6223, 6239, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_250 :
    b6r1_03bbba_evBoxOk 6 ⟨6239, 6255, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_251 :
    b6r1_03bbba_evBoxOk 6 ⟨6255, 6271, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_252 :
    b6r1_03bbba_evBoxOk 6 ⟨6271, 6287, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_253 :
    b6r1_03bbba_evBoxOk 6 ⟨6287, 6303, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_254 :
    b6r1_03bbba_evBoxOk 6 ⟨6303, 6319, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_255 :
    b6r1_03bbba_evBoxOk 6 ⟨6319, 6335, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_256 :
    b6r1_03bbba_evBoxOk 6 ⟨6335, 6351, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_257 :
    b6r1_03bbba_evBoxOk 6 ⟨6351, 6367, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_258 :
    b6r1_03bbba_evBoxOk 6 ⟨6367, 6383, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_259 :
    b6r1_03bbba_evBoxOk 6 ⟨6383, 6399, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_260 :
    b6r1_03bbba_evBoxOk 6 ⟨6399, 6415, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_261 :
    b6r1_03bbba_evBoxOk 6 ⟨6415, 6431, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_262 :
    b6r1_03bbba_evBoxOk 6 ⟨6431, 6447, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_263 :
    b6r1_03bbba_evBoxOk 6 ⟨6447, 6463, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_264 :
    b6r1_03bbba_evBoxOk 6 ⟨6463, 6479, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_265 :
    b6r1_03bbba_evBoxOk 6 ⟨6479, 6511, 512, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_266 :
    b6r1_03bbba_evBoxOk 6 ⟨6511, 6543, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_267 :
    b6r1_03bbba_evBoxOk 6 ⟨6543, 6575, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_268 :
    b6r1_03bbba_evBoxOk 6 ⟨6575, 6607, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_269 :
    b6r1_03bbba_evBoxOk 6 ⟨6607, 6639, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_270 :
    b6r1_03bbba_evBoxOk 6 ⟨6639, 6671, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_271 :
    b6r1_03bbba_evBoxOk 6 ⟨6671, 6703, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_272 :
    b6r1_03bbba_evBoxOk 6 ⟨6703, 6735, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_273 :
    b6r1_03bbba_evBoxOk 6 ⟨6735, 6767, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_274 :
    b6r1_03bbba_evBoxOk 6 ⟨6767, 6799, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_275 :
    b6r1_03bbba_evBoxOk 6 ⟨6799, 6831, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_276 :
    b6r1_03bbba_evBoxOk 6 ⟨6831, 6863, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_277 :
    b6r1_03bbba_evBoxOk 6 ⟨6863, 6895, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_278 :
    b6r1_03bbba_evBoxOk 6 ⟨6895, 6927, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_279 :
    b6r1_03bbba_evBoxOk 6 ⟨6927, 6959, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_280 :
    b6r1_03bbba_evBoxOk 6 ⟨6959, 6991, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_281 :
    b6r1_03bbba_evBoxOk 6 ⟨6991, 7023, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_282 :
    b6r1_03bbba_evBoxOk 6 ⟨7023, 7055, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_283 :
    b6r1_03bbba_evBoxOk 6 ⟨7055, 7119, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_284 :
    b6r1_03bbba_evBoxOk 6 ⟨7119, 7183, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_285 :
    b6r1_03bbba_evBoxOk 6 ⟨7183, 7247, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_286 :
    b6r1_03bbba_evBoxOk 6 ⟨7247, 7311, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_287 :
    b6r1_03bbba_evBoxOk 6 ⟨7311, 7375, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_288 :
    b6r1_03bbba_evBoxOk 6 ⟨7375, 7439, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_289 :
    b6r1_03bbba_evBoxOk 6 ⟨7439, 7503, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_290 :
    b6r1_03bbba_evBoxOk 6 ⟨7503, 7567, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_291 :
    b6r1_03bbba_evBoxOk 6 ⟨7567, 7631, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_292 :
    b6r1_03bbba_evBoxOk 6 ⟨7631, 7695, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_293 :
    b6r1_03bbba_evBoxOk 6 ⟨7695, 7759, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_294 :
    b6r1_03bbba_evBoxOk 6 ⟨7759, 7823, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_295 :
    b6r1_03bbba_evBoxOk 6 ⟨7823, 7887, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_296 :
    b6r1_03bbba_evBoxOk 6 ⟨7887, 7951, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_297 :
    b6r1_03bbba_evBoxOk 6 ⟨7951, 8015, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_298 :
    b6r1_03bbba_evBoxOk 6 ⟨8015, 8079, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_299 :
    b6r1_03bbba_evBoxOk 6 ⟨8079, 8207, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_300 :
    b6r1_03bbba_evBoxOk 6 ⟨8207, 8335, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_301 :
    b6r1_03bbba_evBoxOk 6 ⟨8335, 8463, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_302 :
    b6r1_03bbba_evBoxOk 6 ⟨8463, 8591, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_303 :
    b6r1_03bbba_evBoxOk 6 ⟨8591, 8719, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_304 :
    b6r1_03bbba_evBoxOk 6 ⟨8719, 8847, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_305 :
    b6r1_03bbba_evBoxOk 6 ⟨8847, 8975, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_306 :
    b6r1_03bbba_evBoxOk 6 ⟨8975, 9103, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_307 :
    b6r1_03bbba_evBoxOk 6 ⟨9103, 9231, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_308 :
    b6r1_03bbba_evBoxOk 6 ⟨9231, 9359, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_309 :
    b6r1_03bbba_evBoxOk 6 ⟨9359, 9487, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_310 :
    b6r1_03bbba_evBoxOk 6 ⟨9487, 9615, 512, 15, 5, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_311 :
    b6r1_03bbba_evBoxOk 6 ⟨9615, 9743, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_312 :
    b6r1_03bbba_evBoxOk 6 ⟨9743, 9871, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_313 :
    b6r1_03bbba_evBoxOk 6 ⟨9871, 9999, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_314 :
    b6r1_03bbba_evBoxOk 6 ⟨9999, 10255, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_315 :
    b6r1_03bbba_evBoxOk 6 ⟨10255, 10511, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_316 :
    b6r1_03bbba_evBoxOk 6 ⟨10511, 10767, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_317 :
    b6r1_03bbba_evBoxOk 6 ⟨10767, 11023, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_318 :
    b6r1_03bbba_evBoxOk 6 ⟨11023, 11279, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_319 :
    b6r1_03bbba_evBoxOk 6 ⟨11279, 11535, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_320 :
    b6r1_03bbba_evBoxOk 6 ⟨11535, 11791, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_321 :
    b6r1_03bbba_evBoxOk 6 ⟨11791, 12047, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_322 :
    b6r1_03bbba_evBoxOk 6 ⟨12047, 12303, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_323 :
    b6r1_03bbba_evBoxOk 6 ⟨12303, 12559, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_324 :
    b6r1_03bbba_evBoxOk 6 ⟨12559, 12815, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_325 :
    b6r1_03bbba_evBoxOk 6 ⟨12815, 13071, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_326 :
    b6r1_03bbba_evBoxOk 6 ⟨13071, 13327, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_327 :
    b6r1_03bbba_evBoxOk 6 ⟨13327, 13583, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_328 :
    b6r1_03bbba_evBoxOk 6 ⟨13583, 13839, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_329 :
    b6r1_03bbba_evBoxOk 6 ⟨13839, 14095, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_330 :
    b6r1_03bbba_evBoxOk 6 ⟨14095, 14607, 512, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_331 :
    b6r1_03bbba_evBoxOk 6 ⟨14607, 15119, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_332 :
    b6r1_03bbba_evBoxOk 6 ⟨15119, 15631, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_333 :
    b6r1_03bbba_evBoxOk 6 ⟨15631, 16143, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_334 :
    b6r1_03bbba_evBoxOk 6 ⟨16143, 16655, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_335 :
    b6r1_03bbba_evBoxOk 6 ⟨16655, 17167, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_336 :
    b6r1_03bbba_evBoxOk 6 ⟨17167, 17679, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_337 :
    b6r1_03bbba_evBoxOk 6 ⟨17679, 18191, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_338 :
    b6r1_03bbba_evBoxOk 6 ⟨18191, 18703, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_339 :
    b6r1_03bbba_evBoxOk 6 ⟨18703, 19215, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_340 :
    b6r1_03bbba_evBoxOk 6 ⟨19215, 19727, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_341 :
    b6r1_03bbba_evBoxOk 6 ⟨19727, 20239, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_342 :
    b6r1_03bbba_evBoxOk 6 ⟨20239, 20751, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_343 :
    b6r1_03bbba_evBoxOk 6 ⟨20751, 21263, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_344 :
    b6r1_03bbba_evBoxOk 6 ⟨21263, 21775, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_345 :
    b6r1_03bbba_evBoxOk 6 ⟨21775, 22287, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_346 :
    b6r1_03bbba_evBoxOk 6 ⟨22287, 22799, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_347 :
    b6r1_03bbba_evBoxOk 6 ⟨22799, 23823, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_348 :
    b6r1_03bbba_evBoxOk 6 ⟨23823, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      4199 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      7 1 (b6r1_03bbba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_59 <|
  hr
private theorem b6r1_03bbba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      4759 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      4199 512 (b6r1_03bbba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_119 <|
  hr
private theorem b6r1_03bbba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      5335 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      4759 512 (b6r1_03bbba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_179 <|
  hr
private theorem b6r1_03bbba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      6079 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      5335 512 (b6r1_03bbba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_239 <|
  hr
private theorem b6r1_03bbba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      8207 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      6079 512 (b6r1_03bbba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_299 <|
  hr
private theorem b6r1_03bbba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      8207 512 b6r1_03bbba_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbba_ev6_348 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r1_03bbba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      6 48 1
      7 1 b6r1_03bbba_ev6_boxes = true :=
  b6r1_03bbba_ev6_ok_s0 <|
  b6r1_03bbba_ev6_ok_s1 <|
  b6r1_03bbba_ev6_ok_s2 <|
  b6r1_03bbba_ev6_ok_s3 <|
  b6r1_03bbba_ev6_ok_s4 <|
  b6r1_03bbba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
