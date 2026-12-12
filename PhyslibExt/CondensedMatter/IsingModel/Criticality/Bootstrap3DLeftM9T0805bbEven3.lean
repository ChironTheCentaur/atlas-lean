/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805bbCore

/-!
# Mixed Even Chunk 3 for `[0.51675,0.517]x[1.3985,1.399]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t08_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_05bb_ev6_0 :
    m9t08_05bb_evBoxOk 6 ⟨896, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_1 :
    m9t08_05bb_evBoxOk 6 ⟨897, 898, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_2 :
    m9t08_05bb_evBoxOk 6 ⟨1796, 1797, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_3 :
    m9t08_05bb_evBoxOk 6 ⟨1797, 1798, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_4 :
    m9t08_05bb_evBoxOk 6 ⟨1798, 1799, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_5 :
    m9t08_05bb_evBoxOk 6 ⟨1799, 1800, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_6 :
    m9t08_05bb_evBoxOk 6 ⟨3600, 3601, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_7 :
    m9t08_05bb_evBoxOk 6 ⟨3601, 3602, 512, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_8 :
    m9t08_05bb_evBoxOk 6 ⟨3602, 3603, 512, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_9 :
    m9t08_05bb_evBoxOk 6 ⟨3603, 3604, 512, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_10 :
    m9t08_05bb_evBoxOk 6 ⟨3604, 3605, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_11 :
    m9t08_05bb_evBoxOk 6 ⟨3605, 3607, 512, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_12 :
    m9t08_05bb_evBoxOk 6 ⟨3607, 3609, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_13 :
    m9t08_05bb_evBoxOk 6 ⟨3609, 3611, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_14 :
    m9t08_05bb_evBoxOk 6 ⟨3611, 3615, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_15 :
    m9t08_05bb_evBoxOk 6 ⟨3615, 3619, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_16 :
    m9t08_05bb_evBoxOk 6 ⟨3619, 3623, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_17 :
    m9t08_05bb_evBoxOk 6 ⟨3623, 3627, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_18 :
    m9t08_05bb_evBoxOk 6 ⟨3627, 3635, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_19 :
    m9t08_05bb_evBoxOk 6 ⟨3635, 3643, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_20 :
    m9t08_05bb_evBoxOk 6 ⟨3643, 3651, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_21 :
    m9t08_05bb_evBoxOk 6 ⟨3651, 3659, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_22 :
    m9t08_05bb_evBoxOk 6 ⟨3659, 3667, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_23 :
    m9t08_05bb_evBoxOk 6 ⟨3667, 3675, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_24 :
    m9t08_05bb_evBoxOk 6 ⟨3675, 3683, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_25 :
    m9t08_05bb_evBoxOk 6 ⟨3683, 3691, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_26 :
    m9t08_05bb_evBoxOk 6 ⟨3691, 3699, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_27 :
    m9t08_05bb_evBoxOk 6 ⟨3699, 3707, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_28 :
    m9t08_05bb_evBoxOk 6 ⟨3707, 3715, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_29 :
    m9t08_05bb_evBoxOk 6 ⟨3715, 3723, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_30 :
    m9t08_05bb_evBoxOk 6 ⟨3723, 3731, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_31 :
    m9t08_05bb_evBoxOk 6 ⟨3731, 3747, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_32 :
    m9t08_05bb_evBoxOk 6 ⟨3747, 3763, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_33 :
    m9t08_05bb_evBoxOk 6 ⟨3763, 3779, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_34 :
    m9t08_05bb_evBoxOk 6 ⟨3779, 3795, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_35 :
    m9t08_05bb_evBoxOk 6 ⟨3795, 3811, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_36 :
    m9t08_05bb_evBoxOk 6 ⟨3811, 3827, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_37 :
    m9t08_05bb_evBoxOk 6 ⟨3827, 3843, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_38 :
    m9t08_05bb_evBoxOk 6 ⟨3843, 3859, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_39 :
    m9t08_05bb_evBoxOk 6 ⟨3859, 3875, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_40 :
    m9t08_05bb_evBoxOk 6 ⟨3875, 3891, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_41 :
    m9t08_05bb_evBoxOk 6 ⟨3891, 3907, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_42 :
    m9t08_05bb_evBoxOk 6 ⟨3907, 3923, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_43 :
    m9t08_05bb_evBoxOk 6 ⟨3923, 3939, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_44 :
    m9t08_05bb_evBoxOk 6 ⟨3939, 3955, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_45 :
    m9t08_05bb_evBoxOk 6 ⟨3955, 3971, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_46 :
    m9t08_05bb_evBoxOk 6 ⟨3971, 3987, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_47 :
    m9t08_05bb_evBoxOk 6 ⟨3987, 4003, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_48 :
    m9t08_05bb_evBoxOk 6 ⟨4003, 4019, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_49 :
    m9t08_05bb_evBoxOk 6 ⟨4019, 4035, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_50 :
    m9t08_05bb_evBoxOk 6 ⟨4035, 4051, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_51 :
    m9t08_05bb_evBoxOk 6 ⟨4051, 4059, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_52 :
    m9t08_05bb_evBoxOk 6 ⟨4059, 4067, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_53 :
    m9t08_05bb_evBoxOk 6 ⟨4067, 4075, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_54 :
    m9t08_05bb_evBoxOk 6 ⟨4075, 4083, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_55 :
    m9t08_05bb_evBoxOk 6 ⟨4083, 4091, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_56 :
    m9t08_05bb_evBoxOk 6 ⟨4091, 4099, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_57 :
    m9t08_05bb_evBoxOk 6 ⟨4099, 4107, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_58 :
    m9t08_05bb_evBoxOk 6 ⟨4107, 4115, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_59 :
    m9t08_05bb_evBoxOk 6 ⟨4115, 4123, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_60 :
    m9t08_05bb_evBoxOk 6 ⟨4123, 4131, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_61 :
    m9t08_05bb_evBoxOk 6 ⟨4131, 4139, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_62 :
    m9t08_05bb_evBoxOk 6 ⟨4139, 4147, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_63 :
    m9t08_05bb_evBoxOk 6 ⟨4147, 4155, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_64 :
    m9t08_05bb_evBoxOk 6 ⟨4155, 4163, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_65 :
    m9t08_05bb_evBoxOk 6 ⟨4163, 4171, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_66 :
    m9t08_05bb_evBoxOk 6 ⟨4171, 4179, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_67 :
    m9t08_05bb_evBoxOk 6 ⟨4179, 4187, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_68 :
    m9t08_05bb_evBoxOk 6 ⟨4187, 4195, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_69 :
    m9t08_05bb_evBoxOk 6 ⟨4195, 4203, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_70 :
    m9t08_05bb_evBoxOk 6 ⟨4203, 4211, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_71 :
    m9t08_05bb_evBoxOk 6 ⟨4211, 4219, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_72 :
    m9t08_05bb_evBoxOk 6 ⟨4219, 4227, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_73 :
    m9t08_05bb_evBoxOk 6 ⟨4227, 4235, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_74 :
    m9t08_05bb_evBoxOk 6 ⟨4235, 4243, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_75 :
    m9t08_05bb_evBoxOk 6 ⟨4243, 4251, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_76 :
    m9t08_05bb_evBoxOk 6 ⟨4251, 4259, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_77 :
    m9t08_05bb_evBoxOk 6 ⟨4259, 4263, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_78 :
    m9t08_05bb_evBoxOk 6 ⟨4263, 4267, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_79 :
    m9t08_05bb_evBoxOk 6 ⟨4267, 4271, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_80 :
    m9t08_05bb_evBoxOk 6 ⟨4271, 4275, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_81 :
    m9t08_05bb_evBoxOk 6 ⟨4275, 4279, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_82 :
    m9t08_05bb_evBoxOk 6 ⟨4279, 4283, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_83 :
    m9t08_05bb_evBoxOk 6 ⟨4283, 4287, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_84 :
    m9t08_05bb_evBoxOk 6 ⟨4287, 4291, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_85 :
    m9t08_05bb_evBoxOk 6 ⟨4291, 4295, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_86 :
    m9t08_05bb_evBoxOk 6 ⟨4295, 4299, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_87 :
    m9t08_05bb_evBoxOk 6 ⟨4299, 4303, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_88 :
    m9t08_05bb_evBoxOk 6 ⟨4303, 4307, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_89 :
    m9t08_05bb_evBoxOk 6 ⟨4307, 4311, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_90 :
    m9t08_05bb_evBoxOk 6 ⟨4311, 4315, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_91 :
    m9t08_05bb_evBoxOk 6 ⟨4315, 4319, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_92 :
    m9t08_05bb_evBoxOk 6 ⟨4319, 4323, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_93 :
    m9t08_05bb_evBoxOk 6 ⟨4323, 4327, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_94 :
    m9t08_05bb_evBoxOk 6 ⟨4327, 4331, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_95 :
    m9t08_05bb_evBoxOk 6 ⟨4331, 4335, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_96 :
    m9t08_05bb_evBoxOk 6 ⟨4335, 4339, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_97 :
    m9t08_05bb_evBoxOk 6 ⟨4339, 4343, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_98 :
    m9t08_05bb_evBoxOk 6 ⟨4343, 4347, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_99 :
    m9t08_05bb_evBoxOk 6 ⟨4347, 4351, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_100 :
    m9t08_05bb_evBoxOk 6 ⟨4351, 4355, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_101 :
    m9t08_05bb_evBoxOk 6 ⟨4355, 4359, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_102 :
    m9t08_05bb_evBoxOk 6 ⟨4359, 4363, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_103 :
    m9t08_05bb_evBoxOk 6 ⟨4363, 4367, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_104 :
    m9t08_05bb_evBoxOk 6 ⟨4367, 4371, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_105 :
    m9t08_05bb_evBoxOk 6 ⟨4371, 4375, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_106 :
    m9t08_05bb_evBoxOk 6 ⟨4375, 4379, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_107 :
    m9t08_05bb_evBoxOk 6 ⟨4379, 4383, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_108 :
    m9t08_05bb_evBoxOk 6 ⟨4383, 4387, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_109 :
    m9t08_05bb_evBoxOk 6 ⟨4387, 4391, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_110 :
    m9t08_05bb_evBoxOk 6 ⟨4391, 4395, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_111 :
    m9t08_05bb_evBoxOk 6 ⟨4395, 4403, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_112 :
    m9t08_05bb_evBoxOk 6 ⟨4403, 4411, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_113 :
    m9t08_05bb_evBoxOk 6 ⟨4411, 4419, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_114 :
    m9t08_05bb_evBoxOk 6 ⟨4419, 4427, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_115 :
    m9t08_05bb_evBoxOk 6 ⟨4427, 4435, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_116 :
    m9t08_05bb_evBoxOk 6 ⟨4435, 4443, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_117 :
    m9t08_05bb_evBoxOk 6 ⟨4443, 4451, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_118 :
    m9t08_05bb_evBoxOk 6 ⟨4451, 4459, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_119 :
    m9t08_05bb_evBoxOk 6 ⟨4459, 4467, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_120 :
    m9t08_05bb_evBoxOk 6 ⟨4467, 4475, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_121 :
    m9t08_05bb_evBoxOk 6 ⟨4475, 4483, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_122 :
    m9t08_05bb_evBoxOk 6 ⟨4483, 4491, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_123 :
    m9t08_05bb_evBoxOk 6 ⟨4491, 4499, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_124 :
    m9t08_05bb_evBoxOk 6 ⟨4499, 4507, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_125 :
    m9t08_05bb_evBoxOk 6 ⟨4507, 4515, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_126 :
    m9t08_05bb_evBoxOk 6 ⟨4515, 4523, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_127 :
    m9t08_05bb_evBoxOk 6 ⟨4523, 4531, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_128 :
    m9t08_05bb_evBoxOk 6 ⟨4531, 4539, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_129 :
    m9t08_05bb_evBoxOk 6 ⟨4539, 4547, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_130 :
    m9t08_05bb_evBoxOk 6 ⟨4547, 4563, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_131 :
    m9t08_05bb_evBoxOk 6 ⟨4563, 4579, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_132 :
    m9t08_05bb_evBoxOk 6 ⟨4579, 4595, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_133 :
    m9t08_05bb_evBoxOk 6 ⟨4595, 4611, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_134 :
    m9t08_05bb_evBoxOk 6 ⟨4611, 4627, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_135 :
    m9t08_05bb_evBoxOk 6 ⟨4627, 4643, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_136 :
    m9t08_05bb_evBoxOk 6 ⟨4643, 4659, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_137 :
    m9t08_05bb_evBoxOk 6 ⟨4659, 4675, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_138 :
    m9t08_05bb_evBoxOk 6 ⟨4675, 4691, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_139 :
    m9t08_05bb_evBoxOk 6 ⟨4691, 4707, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_140 :
    m9t08_05bb_evBoxOk 6 ⟨4707, 4723, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_141 :
    m9t08_05bb_evBoxOk 6 ⟨4723, 4739, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_142 :
    m9t08_05bb_evBoxOk 6 ⟨4739, 4755, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_143 :
    m9t08_05bb_evBoxOk 6 ⟨4755, 4771, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_144 :
    m9t08_05bb_evBoxOk 6 ⟨4771, 4787, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_145 :
    m9t08_05bb_evBoxOk 6 ⟨4787, 4803, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_146 :
    m9t08_05bb_evBoxOk 6 ⟨4803, 4819, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_147 :
    m9t08_05bb_evBoxOk 6 ⟨4819, 4835, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_148 :
    m9t08_05bb_evBoxOk 6 ⟨4835, 4851, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_149 :
    m9t08_05bb_evBoxOk 6 ⟨4851, 4867, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_150 :
    m9t08_05bb_evBoxOk 6 ⟨4867, 4883, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_151 :
    m9t08_05bb_evBoxOk 6 ⟨4883, 4899, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_152 :
    m9t08_05bb_evBoxOk 6 ⟨4899, 4915, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_153 :
    m9t08_05bb_evBoxOk 6 ⟨4915, 4931, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_154 :
    m9t08_05bb_evBoxOk 6 ⟨4931, 4947, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_155 :
    m9t08_05bb_evBoxOk 6 ⟨4947, 4963, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_156 :
    m9t08_05bb_evBoxOk 6 ⟨4963, 4979, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_157 :
    m9t08_05bb_evBoxOk 6 ⟨4979, 4995, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_158 :
    m9t08_05bb_evBoxOk 6 ⟨4995, 5011, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_159 :
    m9t08_05bb_evBoxOk 6 ⟨5011, 5027, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_160 :
    m9t08_05bb_evBoxOk 6 ⟨5027, 5043, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_161 :
    m9t08_05bb_evBoxOk 6 ⟨5043, 5059, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_162 :
    m9t08_05bb_evBoxOk 6 ⟨5059, 5075, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_163 :
    m9t08_05bb_evBoxOk 6 ⟨5075, 5091, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_164 :
    m9t08_05bb_evBoxOk 6 ⟨5091, 5107, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_165 :
    m9t08_05bb_evBoxOk 6 ⟨5107, 5123, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_166 :
    m9t08_05bb_evBoxOk 6 ⟨5123, 5139, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_167 :
    m9t08_05bb_evBoxOk 6 ⟨5139, 5155, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_168 :
    m9t08_05bb_evBoxOk 6 ⟨5155, 5171, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_169 :
    m9t08_05bb_evBoxOk 6 ⟨5171, 5187, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_170 :
    m9t08_05bb_evBoxOk 6 ⟨5187, 5203, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_171 :
    m9t08_05bb_evBoxOk 6 ⟨5203, 5219, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_172 :
    m9t08_05bb_evBoxOk 6 ⟨5219, 5235, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_173 :
    m9t08_05bb_evBoxOk 6 ⟨5235, 5251, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_174 :
    m9t08_05bb_evBoxOk 6 ⟨5251, 5259, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_175 :
    m9t08_05bb_evBoxOk 6 ⟨5259, 5267, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_176 :
    m9t08_05bb_evBoxOk 6 ⟨5267, 5275, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_177 :
    m9t08_05bb_evBoxOk 6 ⟨5275, 5283, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_178 :
    m9t08_05bb_evBoxOk 6 ⟨5283, 5291, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_179 :
    m9t08_05bb_evBoxOk 6 ⟨5291, 5299, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_180 :
    m9t08_05bb_evBoxOk 6 ⟨5299, 5307, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_181 :
    m9t08_05bb_evBoxOk 6 ⟨5307, 5315, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_182 :
    m9t08_05bb_evBoxOk 6 ⟨5315, 5323, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_183 :
    m9t08_05bb_evBoxOk 6 ⟨5323, 5331, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_184 :
    m9t08_05bb_evBoxOk 6 ⟨5331, 5339, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_185 :
    m9t08_05bb_evBoxOk 6 ⟨5339, 5347, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_186 :
    m9t08_05bb_evBoxOk 6 ⟨5347, 5355, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_187 :
    m9t08_05bb_evBoxOk 6 ⟨5355, 5363, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_188 :
    m9t08_05bb_evBoxOk 6 ⟨5363, 5371, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_189 :
    m9t08_05bb_evBoxOk 6 ⟨5371, 5379, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_190 :
    m9t08_05bb_evBoxOk 6 ⟨5379, 5387, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_191 :
    m9t08_05bb_evBoxOk 6 ⟨5387, 5395, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_192 :
    m9t08_05bb_evBoxOk 6 ⟨5395, 5403, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_193 :
    m9t08_05bb_evBoxOk 6 ⟨5403, 5411, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_194 :
    m9t08_05bb_evBoxOk 6 ⟨5411, 5419, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_195 :
    m9t08_05bb_evBoxOk 6 ⟨5419, 5427, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_196 :
    m9t08_05bb_evBoxOk 6 ⟨5427, 5435, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_197 :
    m9t08_05bb_evBoxOk 6 ⟨5435, 5443, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_198 :
    m9t08_05bb_evBoxOk 6 ⟨5443, 5451, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_199 :
    m9t08_05bb_evBoxOk 6 ⟨5451, 5459, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_200 :
    m9t08_05bb_evBoxOk 6 ⟨5459, 5467, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_201 :
    m9t08_05bb_evBoxOk 6 ⟨5467, 5475, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_202 :
    m9t08_05bb_evBoxOk 6 ⟨5475, 5483, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_203 :
    m9t08_05bb_evBoxOk 6 ⟨5483, 5491, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_204 :
    m9t08_05bb_evBoxOk 6 ⟨5491, 5499, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_205 :
    m9t08_05bb_evBoxOk 6 ⟨5499, 5507, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_206 :
    m9t08_05bb_evBoxOk 6 ⟨5507, 5515, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_207 :
    m9t08_05bb_evBoxOk 6 ⟨5515, 5523, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_208 :
    m9t08_05bb_evBoxOk 6 ⟨5523, 5531, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_209 :
    m9t08_05bb_evBoxOk 6 ⟨5531, 5539, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_210 :
    m9t08_05bb_evBoxOk 6 ⟨5539, 5547, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_211 :
    m9t08_05bb_evBoxOk 6 ⟨5547, 5555, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_212 :
    m9t08_05bb_evBoxOk 6 ⟨5555, 5563, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_213 :
    m9t08_05bb_evBoxOk 6 ⟨5563, 5571, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_214 :
    m9t08_05bb_evBoxOk 6 ⟨5571, 5579, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_215 :
    m9t08_05bb_evBoxOk 6 ⟨5579, 5587, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_216 :
    m9t08_05bb_evBoxOk 6 ⟨5587, 5595, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_217 :
    m9t08_05bb_evBoxOk 6 ⟨5595, 5603, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_218 :
    m9t08_05bb_evBoxOk 6 ⟨5603, 5611, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_219 :
    m9t08_05bb_evBoxOk 6 ⟨5611, 5619, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_220 :
    m9t08_05bb_evBoxOk 6 ⟨5619, 5627, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_221 :
    m9t08_05bb_evBoxOk 6 ⟨5627, 5635, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_222 :
    m9t08_05bb_evBoxOk 6 ⟨5635, 5643, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_223 :
    m9t08_05bb_evBoxOk 6 ⟨5643, 5651, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_224 :
    m9t08_05bb_evBoxOk 6 ⟨5651, 5659, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_225 :
    m9t08_05bb_evBoxOk 6 ⟨5659, 5667, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_226 :
    m9t08_05bb_evBoxOk 6 ⟨5667, 5675, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_227 :
    m9t08_05bb_evBoxOk 6 ⟨5675, 5683, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_228 :
    m9t08_05bb_evBoxOk 6 ⟨5683, 5691, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_229 :
    m9t08_05bb_evBoxOk 6 ⟨5691, 5699, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_230 :
    m9t08_05bb_evBoxOk 6 ⟨5699, 5707, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_231 :
    m9t08_05bb_evBoxOk 6 ⟨5707, 5715, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_232 :
    m9t08_05bb_evBoxOk 6 ⟨5715, 5723, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_233 :
    m9t08_05bb_evBoxOk 6 ⟨5723, 5731, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_234 :
    m9t08_05bb_evBoxOk 6 ⟨5731, 5739, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_235 :
    m9t08_05bb_evBoxOk 6 ⟨5739, 5747, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_236 :
    m9t08_05bb_evBoxOk 6 ⟨5747, 5755, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_237 :
    m9t08_05bb_evBoxOk 6 ⟨5755, 5763, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_238 :
    m9t08_05bb_evBoxOk 6 ⟨5763, 5771, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_239 :
    m9t08_05bb_evBoxOk 6 ⟨5771, 5779, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_240 :
    m9t08_05bb_evBoxOk 6 ⟨5779, 5787, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_241 :
    m9t08_05bb_evBoxOk 6 ⟨5787, 5795, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_242 :
    m9t08_05bb_evBoxOk 6 ⟨5795, 5811, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_243 :
    m9t08_05bb_evBoxOk 6 ⟨5811, 5827, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_244 :
    m9t08_05bb_evBoxOk 6 ⟨5827, 5843, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_245 :
    m9t08_05bb_evBoxOk 6 ⟨5843, 5859, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_246 :
    m9t08_05bb_evBoxOk 6 ⟨5859, 5875, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_247 :
    m9t08_05bb_evBoxOk 6 ⟨5875, 5891, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_248 :
    m9t08_05bb_evBoxOk 6 ⟨5891, 5907, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_249 :
    m9t08_05bb_evBoxOk 6 ⟨5907, 5923, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_250 :
    m9t08_05bb_evBoxOk 6 ⟨5923, 5939, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_251 :
    m9t08_05bb_evBoxOk 6 ⟨5939, 5955, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_252 :
    m9t08_05bb_evBoxOk 6 ⟨5955, 5971, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_253 :
    m9t08_05bb_evBoxOk 6 ⟨5971, 5987, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_254 :
    m9t08_05bb_evBoxOk 6 ⟨5987, 6003, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_255 :
    m9t08_05bb_evBoxOk 6 ⟨6003, 6019, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_256 :
    m9t08_05bb_evBoxOk 6 ⟨6019, 6035, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_257 :
    m9t08_05bb_evBoxOk 6 ⟨6035, 6051, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_258 :
    m9t08_05bb_evBoxOk 6 ⟨6051, 6067, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_259 :
    m9t08_05bb_evBoxOk 6 ⟨6067, 6083, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_260 :
    m9t08_05bb_evBoxOk 6 ⟨6083, 6099, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_261 :
    m9t08_05bb_evBoxOk 6 ⟨6099, 6115, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_262 :
    m9t08_05bb_evBoxOk 6 ⟨6115, 6131, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_263 :
    m9t08_05bb_evBoxOk 6 ⟨6131, 6147, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_264 :
    m9t08_05bb_evBoxOk 6 ⟨6147, 6163, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_265 :
    m9t08_05bb_evBoxOk 6 ⟨6163, 6179, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_266 :
    m9t08_05bb_evBoxOk 6 ⟨6179, 6195, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_267 :
    m9t08_05bb_evBoxOk 6 ⟨6195, 6211, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_268 :
    m9t08_05bb_evBoxOk 6 ⟨6211, 6227, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_269 :
    m9t08_05bb_evBoxOk 6 ⟨6227, 6243, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_270 :
    m9t08_05bb_evBoxOk 6 ⟨6243, 6275, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_271 :
    m9t08_05bb_evBoxOk 6 ⟨6275, 6307, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_272 :
    m9t08_05bb_evBoxOk 6 ⟨6307, 6339, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_273 :
    m9t08_05bb_evBoxOk 6 ⟨6339, 6371, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_274 :
    m9t08_05bb_evBoxOk 6 ⟨6371, 6403, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_275 :
    m9t08_05bb_evBoxOk 6 ⟨6403, 6435, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_276 :
    m9t08_05bb_evBoxOk 6 ⟨6435, 6467, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_277 :
    m9t08_05bb_evBoxOk 6 ⟨6467, 6499, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_278 :
    m9t08_05bb_evBoxOk 6 ⟨6499, 6531, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_279 :
    m9t08_05bb_evBoxOk 6 ⟨6531, 6563, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_280 :
    m9t08_05bb_evBoxOk 6 ⟨6563, 6595, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_281 :
    m9t08_05bb_evBoxOk 6 ⟨6595, 6627, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_282 :
    m9t08_05bb_evBoxOk 6 ⟨6627, 6659, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_283 :
    m9t08_05bb_evBoxOk 6 ⟨6659, 6691, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_284 :
    m9t08_05bb_evBoxOk 6 ⟨6691, 6723, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_285 :
    m9t08_05bb_evBoxOk 6 ⟨6723, 6755, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_286 :
    m9t08_05bb_evBoxOk 6 ⟨6755, 6787, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_287 :
    m9t08_05bb_evBoxOk 6 ⟨6787, 6819, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_288 :
    m9t08_05bb_evBoxOk 6 ⟨6819, 6851, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_289 :
    m9t08_05bb_evBoxOk 6 ⟨6851, 6883, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_290 :
    m9t08_05bb_evBoxOk 6 ⟨6883, 6915, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_291 :
    m9t08_05bb_evBoxOk 6 ⟨6915, 6947, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_292 :
    m9t08_05bb_evBoxOk 6 ⟨6947, 6979, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_293 :
    m9t08_05bb_evBoxOk 6 ⟨6979, 7011, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_294 :
    m9t08_05bb_evBoxOk 6 ⟨7011, 7075, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_295 :
    m9t08_05bb_evBoxOk 6 ⟨7075, 7139, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_296 :
    m9t08_05bb_evBoxOk 6 ⟨7139, 7203, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_297 :
    m9t08_05bb_evBoxOk 6 ⟨7203, 7267, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_298 :
    m9t08_05bb_evBoxOk 6 ⟨7267, 7331, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_299 :
    m9t08_05bb_evBoxOk 6 ⟨7331, 7395, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_300 :
    m9t08_05bb_evBoxOk 6 ⟨7395, 7459, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_301 :
    m9t08_05bb_evBoxOk 6 ⟨7459, 7523, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_302 :
    m9t08_05bb_evBoxOk 6 ⟨7523, 7587, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_303 :
    m9t08_05bb_evBoxOk 6 ⟨7587, 7651, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_304 :
    m9t08_05bb_evBoxOk 6 ⟨7651, 7715, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_305 :
    m9t08_05bb_evBoxOk 6 ⟨7715, 7779, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_306 :
    m9t08_05bb_evBoxOk 6 ⟨7779, 7843, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_307 :
    m9t08_05bb_evBoxOk 6 ⟨7843, 7907, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_308 :
    m9t08_05bb_evBoxOk 6 ⟨7907, 7971, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_309 :
    m9t08_05bb_evBoxOk 6 ⟨7971, 8035, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_310 :
    m9t08_05bb_evBoxOk 6 ⟨8035, 8099, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_311 :
    m9t08_05bb_evBoxOk 6 ⟨8099, 8163, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_312 :
    m9t08_05bb_evBoxOk 6 ⟨8163, 8291, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_313 :
    m9t08_05bb_evBoxOk 6 ⟨8291, 8419, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_314 :
    m9t08_05bb_evBoxOk 6 ⟨8419, 8547, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_315 :
    m9t08_05bb_evBoxOk 6 ⟨8547, 8675, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_316 :
    m9t08_05bb_evBoxOk 6 ⟨8675, 8803, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_317 :
    m9t08_05bb_evBoxOk 6 ⟨8803, 8931, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_318 :
    m9t08_05bb_evBoxOk 6 ⟨8931, 9059, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_319 :
    m9t08_05bb_evBoxOk 6 ⟨9059, 9187, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_320 :
    m9t08_05bb_evBoxOk 6 ⟨9187, 9315, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_321 :
    m9t08_05bb_evBoxOk 6 ⟨9315, 9443, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_322 :
    m9t08_05bb_evBoxOk 6 ⟨9443, 9571, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_323 :
    m9t08_05bb_evBoxOk 6 ⟨9571, 9699, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_324 :
    m9t08_05bb_evBoxOk 6 ⟨9699, 9827, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_325 :
    m9t08_05bb_evBoxOk 6 ⟨9827, 9955, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_326 :
    m9t08_05bb_evBoxOk 6 ⟨9955, 10083, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_327 :
    m9t08_05bb_evBoxOk 6 ⟨10083, 10339, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_328 :
    m9t08_05bb_evBoxOk 6 ⟨10339, 10595, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_329 :
    m9t08_05bb_evBoxOk 6 ⟨10595, 10851, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_330 :
    m9t08_05bb_evBoxOk 6 ⟨10851, 11107, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_331 :
    m9t08_05bb_evBoxOk 6 ⟨11107, 11363, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_332 :
    m9t08_05bb_evBoxOk 6 ⟨11363, 11619, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_333 :
    m9t08_05bb_evBoxOk 6 ⟨11619, 11875, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_334 :
    m9t08_05bb_evBoxOk 6 ⟨11875, 12131, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_335 :
    m9t08_05bb_evBoxOk 6 ⟨12131, 12387, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_336 :
    m9t08_05bb_evBoxOk 6 ⟨12387, 12643, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_337 :
    m9t08_05bb_evBoxOk 6 ⟨12643, 12899, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_338 :
    m9t08_05bb_evBoxOk 6 ⟨12899, 13155, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_339 :
    m9t08_05bb_evBoxOk 6 ⟨13155, 13411, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_340 :
    m9t08_05bb_evBoxOk 6 ⟨13411, 13923, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_341 :
    m9t08_05bb_evBoxOk 6 ⟨13923, 14435, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_342 :
    m9t08_05bb_evBoxOk 6 ⟨14435, 14947, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_343 :
    m9t08_05bb_evBoxOk 6 ⟨14947, 15459, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_344 :
    m9t08_05bb_evBoxOk 6 ⟨15459, 15971, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_345 :
    m9t08_05bb_evBoxOk 6 ⟨15971, 16483, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_346 :
    m9t08_05bb_evBoxOk 6 ⟨16483, 16995, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_347 :
    m9t08_05bb_evBoxOk 6 ⟨16995, 17507, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_348 :
    m9t08_05bb_evBoxOk 6 ⟨17507, 18019, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_349 :
    m9t08_05bb_evBoxOk 6 ⟨18019, 18531, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_350 :
    m9t08_05bb_evBoxOk 6 ⟨18531, 19043, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_351 :
    m9t08_05bb_evBoxOk 6 ⟨19043, 19555, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_352 :
    m9t08_05bb_evBoxOk 6 ⟨19555, 20067, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_353 :
    m9t08_05bb_evBoxOk 6 ⟨20067, 20579, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_354 :
    m9t08_05bb_evBoxOk 6 ⟨20579, 21091, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_355 :
    m9t08_05bb_evBoxOk 6 ⟨21091, 21603, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_356 :
    m9t08_05bb_evBoxOk 6 ⟨21603, 22115, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_357 :
    m9t08_05bb_evBoxOk 6 ⟨22115, 23139, 512, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_358 :
    m9t08_05bb_evBoxOk 6 ⟨23139, 24163, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_359 :
    m9t08_05bb_evBoxOk 6 ⟨24163, 25187, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_360 :
    m9t08_05bb_evBoxOk 6 ⟨25187, 26211, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_361 :
    m9t08_05bb_evBoxOk 6 ⟨26211, 27235, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_362 :
    m9t08_05bb_evBoxOk 6 ⟨27235, 28259, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_363 :
    m9t08_05bb_evBoxOk 6 ⟨28259, 29283, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_364 :
    m9t08_05bb_evBoxOk 6 ⟨29283, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      4123 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      7 1 (m9t08_05bb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_59 <|
  hr
private theorem m9t08_05bb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      4467 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      4123 512 (m9t08_05bb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_119 <|
  hr
private theorem m9t08_05bb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      5299 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      4467 512 (m9t08_05bb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_179 <|
  hr
private theorem m9t08_05bb_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      5779 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      5299 512 (m9t08_05bb_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_239 <|
  hr
private theorem m9t08_05bb_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      7395 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      5779 512 (m9t08_05bb_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_299 <|
  hr
private theorem m9t08_05bb_ev6_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      25187 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      7395 512 (m9t08_05bb_ev6_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_359 <|
  hr
private theorem m9t08_05bb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      25187 512 m9t08_05bb_ev6_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_ev6_364 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t08_05bb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_m11 m9t08_05bb_m12 m9t08_05bb_m22
      m9t08_05bb_m11Col m9t08_05bb_m12Col m9t08_05bb_m22Col
      m9t08_05bb_hsI m9t08_05bb_hσI m9t08_05bb_heI
      6 60 1
      7 1 m9t08_05bb_ev6_boxes = true :=
  m9t08_05bb_ev6_ok_s0 <|
  m9t08_05bb_ev6_ok_s1 <|
  m9t08_05bb_ev6_ok_s2 <|
  m9t08_05bb_ev6_ok_s3 <|
  m9t08_05bb_ev6_ok_s4 <|
  m9t08_05bb_ev6_ok_s5 <|
  m9t08_05bb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
