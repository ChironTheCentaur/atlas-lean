/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0807bbaCore

/-!
# Mixed Even Chunk 3 for `[0.51675,0.517]x[1.3995,1.39975]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t08_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_07bba_ev6_0 :
    m9t08_07bba_evBoxOk 6 ⟨1792, 1793, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_1 :
    m9t08_07bba_evBoxOk 6 ⟨1793, 1795, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_2 :
    m9t08_07bba_evBoxOk 6 ⟨1795, 1797, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_3 :
    m9t08_07bba_evBoxOk 6 ⟨1797, 1798, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_4 :
    m9t08_07bba_evBoxOk 6 ⟨1798, 1799, 256, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_5 :
    m9t08_07bba_evBoxOk 6 ⟨1799, 1800, 256, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_6 :
    m9t08_07bba_evBoxOk 6 ⟨3600, 3601, 512, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_7 :
    m9t08_07bba_evBoxOk 6 ⟨3601, 3602, 512, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_8 :
    m9t08_07bba_evBoxOk 6 ⟨3602, 3603, 512, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_9 :
    m9t08_07bba_evBoxOk 6 ⟨3603, 3604, 512, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_10 :
    m9t08_07bba_evBoxOk 6 ⟨3604, 3605, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_11 :
    m9t08_07bba_evBoxOk 6 ⟨3605, 3607, 512, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_12 :
    m9t08_07bba_evBoxOk 6 ⟨3607, 3609, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_13 :
    m9t08_07bba_evBoxOk 6 ⟨3609, 3611, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_14 :
    m9t08_07bba_evBoxOk 6 ⟨3611, 3615, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_15 :
    m9t08_07bba_evBoxOk 6 ⟨3615, 3619, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_16 :
    m9t08_07bba_evBoxOk 6 ⟨3619, 3623, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_17 :
    m9t08_07bba_evBoxOk 6 ⟨3623, 3627, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_18 :
    m9t08_07bba_evBoxOk 6 ⟨3627, 3635, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_19 :
    m9t08_07bba_evBoxOk 6 ⟨3635, 3643, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_20 :
    m9t08_07bba_evBoxOk 6 ⟨3643, 3651, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_21 :
    m9t08_07bba_evBoxOk 6 ⟨3651, 3659, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_22 :
    m9t08_07bba_evBoxOk 6 ⟨3659, 3667, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_23 :
    m9t08_07bba_evBoxOk 6 ⟨3667, 3675, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_24 :
    m9t08_07bba_evBoxOk 6 ⟨3675, 3683, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_25 :
    m9t08_07bba_evBoxOk 6 ⟨3683, 3691, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_26 :
    m9t08_07bba_evBoxOk 6 ⟨3691, 3699, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_27 :
    m9t08_07bba_evBoxOk 6 ⟨3699, 3707, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_28 :
    m9t08_07bba_evBoxOk 6 ⟨3707, 3715, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_29 :
    m9t08_07bba_evBoxOk 6 ⟨3715, 3723, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_30 :
    m9t08_07bba_evBoxOk 6 ⟨3723, 3731, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_31 :
    m9t08_07bba_evBoxOk 6 ⟨3731, 3747, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_32 :
    m9t08_07bba_evBoxOk 6 ⟨3747, 3763, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_33 :
    m9t08_07bba_evBoxOk 6 ⟨3763, 3779, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_34 :
    m9t08_07bba_evBoxOk 6 ⟨3779, 3795, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_35 :
    m9t08_07bba_evBoxOk 6 ⟨3795, 3811, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_36 :
    m9t08_07bba_evBoxOk 6 ⟨3811, 3827, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_37 :
    m9t08_07bba_evBoxOk 6 ⟨3827, 3843, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_38 :
    m9t08_07bba_evBoxOk 6 ⟨3843, 3859, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_39 :
    m9t08_07bba_evBoxOk 6 ⟨3859, 3875, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_40 :
    m9t08_07bba_evBoxOk 6 ⟨3875, 3891, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_41 :
    m9t08_07bba_evBoxOk 6 ⟨3891, 3907, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_42 :
    m9t08_07bba_evBoxOk 6 ⟨3907, 3923, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_43 :
    m9t08_07bba_evBoxOk 6 ⟨3923, 3939, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_44 :
    m9t08_07bba_evBoxOk 6 ⟨3939, 3955, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_45 :
    m9t08_07bba_evBoxOk 6 ⟨3955, 3971, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_46 :
    m9t08_07bba_evBoxOk 6 ⟨3971, 3987, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_47 :
    m9t08_07bba_evBoxOk 6 ⟨3987, 4003, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_48 :
    m9t08_07bba_evBoxOk 6 ⟨4003, 4019, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_49 :
    m9t08_07bba_evBoxOk 6 ⟨4019, 4035, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_50 :
    m9t08_07bba_evBoxOk 6 ⟨4035, 4051, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_51 :
    m9t08_07bba_evBoxOk 6 ⟨4051, 4059, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_52 :
    m9t08_07bba_evBoxOk 6 ⟨4059, 4067, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_53 :
    m9t08_07bba_evBoxOk 6 ⟨4067, 4075, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_54 :
    m9t08_07bba_evBoxOk 6 ⟨4075, 4083, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_55 :
    m9t08_07bba_evBoxOk 6 ⟨4083, 4091, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_56 :
    m9t08_07bba_evBoxOk 6 ⟨4091, 4099, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_57 :
    m9t08_07bba_evBoxOk 6 ⟨4099, 4107, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_58 :
    m9t08_07bba_evBoxOk 6 ⟨4107, 4115, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_59 :
    m9t08_07bba_evBoxOk 6 ⟨4115, 4123, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_60 :
    m9t08_07bba_evBoxOk 6 ⟨4123, 4131, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_61 :
    m9t08_07bba_evBoxOk 6 ⟨4131, 4139, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_62 :
    m9t08_07bba_evBoxOk 6 ⟨4139, 4147, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_63 :
    m9t08_07bba_evBoxOk 6 ⟨4147, 4155, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_64 :
    m9t08_07bba_evBoxOk 6 ⟨4155, 4163, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_65 :
    m9t08_07bba_evBoxOk 6 ⟨4163, 4171, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_66 :
    m9t08_07bba_evBoxOk 6 ⟨4171, 4179, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_67 :
    m9t08_07bba_evBoxOk 6 ⟨4179, 4187, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_68 :
    m9t08_07bba_evBoxOk 6 ⟨4187, 4195, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_69 :
    m9t08_07bba_evBoxOk 6 ⟨4195, 4203, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_70 :
    m9t08_07bba_evBoxOk 6 ⟨4203, 4211, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_71 :
    m9t08_07bba_evBoxOk 6 ⟨4211, 4219, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_72 :
    m9t08_07bba_evBoxOk 6 ⟨4219, 4227, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_73 :
    m9t08_07bba_evBoxOk 6 ⟨4227, 4235, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_74 :
    m9t08_07bba_evBoxOk 6 ⟨4235, 4243, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_75 :
    m9t08_07bba_evBoxOk 6 ⟨4243, 4251, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_76 :
    m9t08_07bba_evBoxOk 6 ⟨4251, 4259, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_77 :
    m9t08_07bba_evBoxOk 6 ⟨4259, 4263, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_78 :
    m9t08_07bba_evBoxOk 6 ⟨4263, 4267, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_79 :
    m9t08_07bba_evBoxOk 6 ⟨4267, 4271, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_80 :
    m9t08_07bba_evBoxOk 6 ⟨4271, 4275, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_81 :
    m9t08_07bba_evBoxOk 6 ⟨4275, 4279, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_82 :
    m9t08_07bba_evBoxOk 6 ⟨4279, 4283, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_83 :
    m9t08_07bba_evBoxOk 6 ⟨4283, 4287, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_84 :
    m9t08_07bba_evBoxOk 6 ⟨4287, 4291, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_85 :
    m9t08_07bba_evBoxOk 6 ⟨4291, 4295, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_86 :
    m9t08_07bba_evBoxOk 6 ⟨4295, 4299, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_87 :
    m9t08_07bba_evBoxOk 6 ⟨4299, 4303, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_88 :
    m9t08_07bba_evBoxOk 6 ⟨4303, 4307, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_89 :
    m9t08_07bba_evBoxOk 6 ⟨4307, 4311, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_90 :
    m9t08_07bba_evBoxOk 6 ⟨4311, 4315, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_91 :
    m9t08_07bba_evBoxOk 6 ⟨4315, 4319, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_92 :
    m9t08_07bba_evBoxOk 6 ⟨4319, 4323, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_93 :
    m9t08_07bba_evBoxOk 6 ⟨4323, 4327, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_94 :
    m9t08_07bba_evBoxOk 6 ⟨4327, 4331, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_95 :
    m9t08_07bba_evBoxOk 6 ⟨4331, 4335, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_96 :
    m9t08_07bba_evBoxOk 6 ⟨4335, 4339, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_97 :
    m9t08_07bba_evBoxOk 6 ⟨4339, 4343, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_98 :
    m9t08_07bba_evBoxOk 6 ⟨4343, 4347, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_99 :
    m9t08_07bba_evBoxOk 6 ⟨4347, 4351, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_100 :
    m9t08_07bba_evBoxOk 6 ⟨4351, 4355, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_101 :
    m9t08_07bba_evBoxOk 6 ⟨4355, 4359, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_102 :
    m9t08_07bba_evBoxOk 6 ⟨4359, 4363, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_103 :
    m9t08_07bba_evBoxOk 6 ⟨4363, 4367, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_104 :
    m9t08_07bba_evBoxOk 6 ⟨4367, 4371, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_105 :
    m9t08_07bba_evBoxOk 6 ⟨4371, 4375, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_106 :
    m9t08_07bba_evBoxOk 6 ⟨4375, 4379, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_107 :
    m9t08_07bba_evBoxOk 6 ⟨4379, 4383, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_108 :
    m9t08_07bba_evBoxOk 6 ⟨4383, 4387, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_109 :
    m9t08_07bba_evBoxOk 6 ⟨4387, 4391, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_110 :
    m9t08_07bba_evBoxOk 6 ⟨4391, 4395, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_111 :
    m9t08_07bba_evBoxOk 6 ⟨4395, 4399, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_112 :
    m9t08_07bba_evBoxOk 6 ⟨4399, 4407, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_113 :
    m9t08_07bba_evBoxOk 6 ⟨4407, 4415, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_114 :
    m9t08_07bba_evBoxOk 6 ⟨4415, 4423, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_115 :
    m9t08_07bba_evBoxOk 6 ⟨4423, 4431, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_116 :
    m9t08_07bba_evBoxOk 6 ⟨4431, 4439, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_117 :
    m9t08_07bba_evBoxOk 6 ⟨4439, 4447, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_118 :
    m9t08_07bba_evBoxOk 6 ⟨4447, 4455, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_119 :
    m9t08_07bba_evBoxOk 6 ⟨4455, 4463, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_120 :
    m9t08_07bba_evBoxOk 6 ⟨4463, 4471, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_121 :
    m9t08_07bba_evBoxOk 6 ⟨4471, 4479, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_122 :
    m9t08_07bba_evBoxOk 6 ⟨4479, 4487, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_123 :
    m9t08_07bba_evBoxOk 6 ⟨4487, 4495, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_124 :
    m9t08_07bba_evBoxOk 6 ⟨4495, 4503, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_125 :
    m9t08_07bba_evBoxOk 6 ⟨4503, 4511, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_126 :
    m9t08_07bba_evBoxOk 6 ⟨4511, 4519, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_127 :
    m9t08_07bba_evBoxOk 6 ⟨4519, 4527, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_128 :
    m9t08_07bba_evBoxOk 6 ⟨4527, 4535, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_129 :
    m9t08_07bba_evBoxOk 6 ⟨4535, 4543, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_130 :
    m9t08_07bba_evBoxOk 6 ⟨4543, 4551, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_131 :
    m9t08_07bba_evBoxOk 6 ⟨4551, 4567, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_132 :
    m9t08_07bba_evBoxOk 6 ⟨4567, 4583, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_133 :
    m9t08_07bba_evBoxOk 6 ⟨4583, 4599, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_134 :
    m9t08_07bba_evBoxOk 6 ⟨4599, 4615, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_135 :
    m9t08_07bba_evBoxOk 6 ⟨4615, 4631, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_136 :
    m9t08_07bba_evBoxOk 6 ⟨4631, 4647, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_137 :
    m9t08_07bba_evBoxOk 6 ⟨4647, 4663, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_138 :
    m9t08_07bba_evBoxOk 6 ⟨4663, 4679, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_139 :
    m9t08_07bba_evBoxOk 6 ⟨4679, 4695, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_140 :
    m9t08_07bba_evBoxOk 6 ⟨4695, 4711, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_141 :
    m9t08_07bba_evBoxOk 6 ⟨4711, 4727, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_142 :
    m9t08_07bba_evBoxOk 6 ⟨4727, 4743, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_143 :
    m9t08_07bba_evBoxOk 6 ⟨4743, 4759, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_144 :
    m9t08_07bba_evBoxOk 6 ⟨4759, 4775, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_145 :
    m9t08_07bba_evBoxOk 6 ⟨4775, 4791, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_146 :
    m9t08_07bba_evBoxOk 6 ⟨4791, 4807, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_147 :
    m9t08_07bba_evBoxOk 6 ⟨4807, 4823, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_148 :
    m9t08_07bba_evBoxOk 6 ⟨4823, 4839, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_149 :
    m9t08_07bba_evBoxOk 6 ⟨4839, 4855, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_150 :
    m9t08_07bba_evBoxOk 6 ⟨4855, 4871, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_151 :
    m9t08_07bba_evBoxOk 6 ⟨4871, 4887, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_152 :
    m9t08_07bba_evBoxOk 6 ⟨4887, 4903, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_153 :
    m9t08_07bba_evBoxOk 6 ⟨4903, 4919, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_154 :
    m9t08_07bba_evBoxOk 6 ⟨4919, 4935, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_155 :
    m9t08_07bba_evBoxOk 6 ⟨4935, 4951, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_156 :
    m9t08_07bba_evBoxOk 6 ⟨4951, 4967, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_157 :
    m9t08_07bba_evBoxOk 6 ⟨4967, 4983, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_158 :
    m9t08_07bba_evBoxOk 6 ⟨4983, 4999, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_159 :
    m9t08_07bba_evBoxOk 6 ⟨4999, 5015, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_160 :
    m9t08_07bba_evBoxOk 6 ⟨5015, 5031, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_161 :
    m9t08_07bba_evBoxOk 6 ⟨5031, 5047, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_162 :
    m9t08_07bba_evBoxOk 6 ⟨5047, 5063, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_163 :
    m9t08_07bba_evBoxOk 6 ⟨5063, 5079, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_164 :
    m9t08_07bba_evBoxOk 6 ⟨5079, 5095, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_165 :
    m9t08_07bba_evBoxOk 6 ⟨5095, 5111, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_166 :
    m9t08_07bba_evBoxOk 6 ⟨5111, 5127, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_167 :
    m9t08_07bba_evBoxOk 6 ⟨5127, 5143, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_168 :
    m9t08_07bba_evBoxOk 6 ⟨5143, 5159, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_169 :
    m9t08_07bba_evBoxOk 6 ⟨5159, 5175, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_170 :
    m9t08_07bba_evBoxOk 6 ⟨5175, 5191, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_171 :
    m9t08_07bba_evBoxOk 6 ⟨5191, 5207, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_172 :
    m9t08_07bba_evBoxOk 6 ⟨5207, 5223, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_173 :
    m9t08_07bba_evBoxOk 6 ⟨5223, 5239, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_174 :
    m9t08_07bba_evBoxOk 6 ⟨5239, 5255, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_175 :
    m9t08_07bba_evBoxOk 6 ⟨5255, 5263, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_176 :
    m9t08_07bba_evBoxOk 6 ⟨5263, 5271, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_177 :
    m9t08_07bba_evBoxOk 6 ⟨5271, 5279, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_178 :
    m9t08_07bba_evBoxOk 6 ⟨5279, 5287, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_179 :
    m9t08_07bba_evBoxOk 6 ⟨5287, 5295, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_180 :
    m9t08_07bba_evBoxOk 6 ⟨5295, 5303, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_181 :
    m9t08_07bba_evBoxOk 6 ⟨5303, 5311, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_182 :
    m9t08_07bba_evBoxOk 6 ⟨5311, 5319, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_183 :
    m9t08_07bba_evBoxOk 6 ⟨5319, 5327, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_184 :
    m9t08_07bba_evBoxOk 6 ⟨5327, 5335, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_185 :
    m9t08_07bba_evBoxOk 6 ⟨5335, 5343, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_186 :
    m9t08_07bba_evBoxOk 6 ⟨5343, 5351, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_187 :
    m9t08_07bba_evBoxOk 6 ⟨5351, 5359, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_188 :
    m9t08_07bba_evBoxOk 6 ⟨5359, 5367, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_189 :
    m9t08_07bba_evBoxOk 6 ⟨5367, 5375, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_190 :
    m9t08_07bba_evBoxOk 6 ⟨5375, 5383, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_191 :
    m9t08_07bba_evBoxOk 6 ⟨5383, 5391, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_192 :
    m9t08_07bba_evBoxOk 6 ⟨5391, 5399, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_193 :
    m9t08_07bba_evBoxOk 6 ⟨5399, 5407, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_194 :
    m9t08_07bba_evBoxOk 6 ⟨5407, 5415, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_195 :
    m9t08_07bba_evBoxOk 6 ⟨5415, 5423, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_196 :
    m9t08_07bba_evBoxOk 6 ⟨5423, 5431, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_197 :
    m9t08_07bba_evBoxOk 6 ⟨5431, 5439, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_198 :
    m9t08_07bba_evBoxOk 6 ⟨5439, 5447, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_199 :
    m9t08_07bba_evBoxOk 6 ⟨5447, 5455, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_200 :
    m9t08_07bba_evBoxOk 6 ⟨5455, 5463, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_201 :
    m9t08_07bba_evBoxOk 6 ⟨5463, 5471, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_202 :
    m9t08_07bba_evBoxOk 6 ⟨5471, 5479, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_203 :
    m9t08_07bba_evBoxOk 6 ⟨5479, 5487, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_204 :
    m9t08_07bba_evBoxOk 6 ⟨5487, 5495, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_205 :
    m9t08_07bba_evBoxOk 6 ⟨5495, 5499, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_206 :
    m9t08_07bba_evBoxOk 6 ⟨5499, 5503, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_207 :
    m9t08_07bba_evBoxOk 6 ⟨5503, 5507, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_208 :
    m9t08_07bba_evBoxOk 6 ⟨5507, 5511, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_209 :
    m9t08_07bba_evBoxOk 6 ⟨5511, 5515, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_210 :
    m9t08_07bba_evBoxOk 6 ⟨5515, 5519, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_211 :
    m9t08_07bba_evBoxOk 6 ⟨5519, 5523, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_212 :
    m9t08_07bba_evBoxOk 6 ⟨5523, 5527, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_213 :
    m9t08_07bba_evBoxOk 6 ⟨5527, 5531, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_214 :
    m9t08_07bba_evBoxOk 6 ⟨5531, 5535, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_215 :
    m9t08_07bba_evBoxOk 6 ⟨5535, 5539, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_216 :
    m9t08_07bba_evBoxOk 6 ⟨5539, 5543, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_217 :
    m9t08_07bba_evBoxOk 6 ⟨5543, 5547, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_218 :
    m9t08_07bba_evBoxOk 6 ⟨5547, 5551, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_219 :
    m9t08_07bba_evBoxOk 6 ⟨5551, 5555, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_220 :
    m9t08_07bba_evBoxOk 6 ⟨5555, 5559, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_221 :
    m9t08_07bba_evBoxOk 6 ⟨5559, 5563, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_222 :
    m9t08_07bba_evBoxOk 6 ⟨5563, 5571, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_223 :
    m9t08_07bba_evBoxOk 6 ⟨5571, 5579, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_224 :
    m9t08_07bba_evBoxOk 6 ⟨5579, 5587, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_225 :
    m9t08_07bba_evBoxOk 6 ⟨5587, 5595, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_226 :
    m9t08_07bba_evBoxOk 6 ⟨5595, 5603, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_227 :
    m9t08_07bba_evBoxOk 6 ⟨5603, 5611, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_228 :
    m9t08_07bba_evBoxOk 6 ⟨5611, 5619, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_229 :
    m9t08_07bba_evBoxOk 6 ⟨5619, 5627, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_230 :
    m9t08_07bba_evBoxOk 6 ⟨5627, 5635, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_231 :
    m9t08_07bba_evBoxOk 6 ⟨5635, 5643, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_232 :
    m9t08_07bba_evBoxOk 6 ⟨5643, 5651, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_233 :
    m9t08_07bba_evBoxOk 6 ⟨5651, 5659, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_234 :
    m9t08_07bba_evBoxOk 6 ⟨5659, 5667, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_235 :
    m9t08_07bba_evBoxOk 6 ⟨5667, 5675, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_236 :
    m9t08_07bba_evBoxOk 6 ⟨5675, 5683, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_237 :
    m9t08_07bba_evBoxOk 6 ⟨5683, 5691, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_238 :
    m9t08_07bba_evBoxOk 6 ⟨5691, 5699, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_239 :
    m9t08_07bba_evBoxOk 6 ⟨5699, 5707, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_240 :
    m9t08_07bba_evBoxOk 6 ⟨5707, 5715, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_241 :
    m9t08_07bba_evBoxOk 6 ⟨5715, 5723, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_242 :
    m9t08_07bba_evBoxOk 6 ⟨5723, 5731, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_243 :
    m9t08_07bba_evBoxOk 6 ⟨5731, 5739, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_244 :
    m9t08_07bba_evBoxOk 6 ⟨5739, 5747, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_245 :
    m9t08_07bba_evBoxOk 6 ⟨5747, 5755, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_246 :
    m9t08_07bba_evBoxOk 6 ⟨5755, 5763, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_247 :
    m9t08_07bba_evBoxOk 6 ⟨5763, 5771, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_248 :
    m9t08_07bba_evBoxOk 6 ⟨5771, 5779, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_249 :
    m9t08_07bba_evBoxOk 6 ⟨5779, 5787, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_250 :
    m9t08_07bba_evBoxOk 6 ⟨5787, 5795, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_251 :
    m9t08_07bba_evBoxOk 6 ⟨5795, 5803, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_252 :
    m9t08_07bba_evBoxOk 6 ⟨5803, 5819, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_253 :
    m9t08_07bba_evBoxOk 6 ⟨5819, 5835, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_254 :
    m9t08_07bba_evBoxOk 6 ⟨5835, 5851, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_255 :
    m9t08_07bba_evBoxOk 6 ⟨5851, 5867, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_256 :
    m9t08_07bba_evBoxOk 6 ⟨5867, 5883, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_257 :
    m9t08_07bba_evBoxOk 6 ⟨5883, 5899, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_258 :
    m9t08_07bba_evBoxOk 6 ⟨5899, 5915, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_259 :
    m9t08_07bba_evBoxOk 6 ⟨5915, 5931, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_260 :
    m9t08_07bba_evBoxOk 6 ⟨5931, 5947, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_261 :
    m9t08_07bba_evBoxOk 6 ⟨5947, 5963, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_262 :
    m9t08_07bba_evBoxOk 6 ⟨5963, 5979, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_263 :
    m9t08_07bba_evBoxOk 6 ⟨5979, 5995, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_264 :
    m9t08_07bba_evBoxOk 6 ⟨5995, 6011, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_265 :
    m9t08_07bba_evBoxOk 6 ⟨6011, 6027, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_266 :
    m9t08_07bba_evBoxOk 6 ⟨6027, 6043, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_267 :
    m9t08_07bba_evBoxOk 6 ⟨6043, 6059, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_268 :
    m9t08_07bba_evBoxOk 6 ⟨6059, 6075, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_269 :
    m9t08_07bba_evBoxOk 6 ⟨6075, 6091, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_270 :
    m9t08_07bba_evBoxOk 6 ⟨6091, 6107, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_271 :
    m9t08_07bba_evBoxOk 6 ⟨6107, 6123, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_272 :
    m9t08_07bba_evBoxOk 6 ⟨6123, 6139, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_273 :
    m9t08_07bba_evBoxOk 6 ⟨6139, 6155, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_274 :
    m9t08_07bba_evBoxOk 6 ⟨6155, 6171, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_275 :
    m9t08_07bba_evBoxOk 6 ⟨6171, 6187, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_276 :
    m9t08_07bba_evBoxOk 6 ⟨6187, 6203, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_277 :
    m9t08_07bba_evBoxOk 6 ⟨6203, 6219, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_278 :
    m9t08_07bba_evBoxOk 6 ⟨6219, 6235, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_279 :
    m9t08_07bba_evBoxOk 6 ⟨6235, 6251, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_280 :
    m9t08_07bba_evBoxOk 6 ⟨6251, 6283, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_281 :
    m9t08_07bba_evBoxOk 6 ⟨6283, 6315, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_282 :
    m9t08_07bba_evBoxOk 6 ⟨6315, 6347, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_283 :
    m9t08_07bba_evBoxOk 6 ⟨6347, 6379, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_284 :
    m9t08_07bba_evBoxOk 6 ⟨6379, 6411, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_285 :
    m9t08_07bba_evBoxOk 6 ⟨6411, 6443, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_286 :
    m9t08_07bba_evBoxOk 6 ⟨6443, 6475, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_287 :
    m9t08_07bba_evBoxOk 6 ⟨6475, 6507, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_288 :
    m9t08_07bba_evBoxOk 6 ⟨6507, 6539, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_289 :
    m9t08_07bba_evBoxOk 6 ⟨6539, 6571, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_290 :
    m9t08_07bba_evBoxOk 6 ⟨6571, 6603, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_291 :
    m9t08_07bba_evBoxOk 6 ⟨6603, 6635, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_292 :
    m9t08_07bba_evBoxOk 6 ⟨6635, 6667, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_293 :
    m9t08_07bba_evBoxOk 6 ⟨6667, 6699, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_294 :
    m9t08_07bba_evBoxOk 6 ⟨6699, 6731, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_295 :
    m9t08_07bba_evBoxOk 6 ⟨6731, 6763, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_296 :
    m9t08_07bba_evBoxOk 6 ⟨6763, 6795, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_297 :
    m9t08_07bba_evBoxOk 6 ⟨6795, 6827, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_298 :
    m9t08_07bba_evBoxOk 6 ⟨6827, 6859, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_299 :
    m9t08_07bba_evBoxOk 6 ⟨6859, 6891, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_300 :
    m9t08_07bba_evBoxOk 6 ⟨6891, 6923, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_301 :
    m9t08_07bba_evBoxOk 6 ⟨6923, 6955, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_302 :
    m9t08_07bba_evBoxOk 6 ⟨6955, 6987, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_303 :
    m9t08_07bba_evBoxOk 6 ⟨6987, 7019, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_304 :
    m9t08_07bba_evBoxOk 6 ⟨7019, 7083, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_305 :
    m9t08_07bba_evBoxOk 6 ⟨7083, 7147, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_306 :
    m9t08_07bba_evBoxOk 6 ⟨7147, 7211, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_307 :
    m9t08_07bba_evBoxOk 6 ⟨7211, 7275, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_308 :
    m9t08_07bba_evBoxOk 6 ⟨7275, 7339, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_309 :
    m9t08_07bba_evBoxOk 6 ⟨7339, 7403, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_310 :
    m9t08_07bba_evBoxOk 6 ⟨7403, 7467, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_311 :
    m9t08_07bba_evBoxOk 6 ⟨7467, 7531, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_312 :
    m9t08_07bba_evBoxOk 6 ⟨7531, 7595, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_313 :
    m9t08_07bba_evBoxOk 6 ⟨7595, 7659, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_314 :
    m9t08_07bba_evBoxOk 6 ⟨7659, 7723, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_315 :
    m9t08_07bba_evBoxOk 6 ⟨7723, 7787, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_316 :
    m9t08_07bba_evBoxOk 6 ⟨7787, 7851, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_317 :
    m9t08_07bba_evBoxOk 6 ⟨7851, 7915, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_318 :
    m9t08_07bba_evBoxOk 6 ⟨7915, 7979, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_319 :
    m9t08_07bba_evBoxOk 6 ⟨7979, 8043, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_320 :
    m9t08_07bba_evBoxOk 6 ⟨8043, 8107, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_321 :
    m9t08_07bba_evBoxOk 6 ⟨8107, 8171, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_322 :
    m9t08_07bba_evBoxOk 6 ⟨8171, 8299, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_323 :
    m9t08_07bba_evBoxOk 6 ⟨8299, 8427, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_324 :
    m9t08_07bba_evBoxOk 6 ⟨8427, 8555, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_325 :
    m9t08_07bba_evBoxOk 6 ⟨8555, 8683, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_326 :
    m9t08_07bba_evBoxOk 6 ⟨8683, 8811, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_327 :
    m9t08_07bba_evBoxOk 6 ⟨8811, 8939, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_328 :
    m9t08_07bba_evBoxOk 6 ⟨8939, 9067, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_329 :
    m9t08_07bba_evBoxOk 6 ⟨9067, 9195, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_330 :
    m9t08_07bba_evBoxOk 6 ⟨9195, 9323, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_331 :
    m9t08_07bba_evBoxOk 6 ⟨9323, 9451, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_332 :
    m9t08_07bba_evBoxOk 6 ⟨9451, 9579, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_333 :
    m9t08_07bba_evBoxOk 6 ⟨9579, 9707, 512, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_334 :
    m9t08_07bba_evBoxOk 6 ⟨9707, 9835, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_335 :
    m9t08_07bba_evBoxOk 6 ⟨9835, 9963, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_336 :
    m9t08_07bba_evBoxOk 6 ⟨9963, 10091, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_337 :
    m9t08_07bba_evBoxOk 6 ⟨10091, 10347, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_338 :
    m9t08_07bba_evBoxOk 6 ⟨10347, 10603, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_339 :
    m9t08_07bba_evBoxOk 6 ⟨10603, 10859, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_340 :
    m9t08_07bba_evBoxOk 6 ⟨10859, 11115, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_341 :
    m9t08_07bba_evBoxOk 6 ⟨11115, 11371, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_342 :
    m9t08_07bba_evBoxOk 6 ⟨11371, 11627, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_343 :
    m9t08_07bba_evBoxOk 6 ⟨11627, 11883, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_344 :
    m9t08_07bba_evBoxOk 6 ⟨11883, 12139, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_345 :
    m9t08_07bba_evBoxOk 6 ⟨12139, 12395, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_346 :
    m9t08_07bba_evBoxOk 6 ⟨12395, 12651, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_347 :
    m9t08_07bba_evBoxOk 6 ⟨12651, 12907, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_348 :
    m9t08_07bba_evBoxOk 6 ⟨12907, 13163, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_349 :
    m9t08_07bba_evBoxOk 6 ⟨13163, 13419, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_350 :
    m9t08_07bba_evBoxOk 6 ⟨13419, 13931, 512, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_351 :
    m9t08_07bba_evBoxOk 6 ⟨13931, 14443, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_352 :
    m9t08_07bba_evBoxOk 6 ⟨14443, 14955, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_353 :
    m9t08_07bba_evBoxOk 6 ⟨14955, 15467, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_354 :
    m9t08_07bba_evBoxOk 6 ⟨15467, 15979, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_355 :
    m9t08_07bba_evBoxOk 6 ⟨15979, 16491, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_356 :
    m9t08_07bba_evBoxOk 6 ⟨16491, 17003, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_357 :
    m9t08_07bba_evBoxOk 6 ⟨17003, 17515, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_358 :
    m9t08_07bba_evBoxOk 6 ⟨17515, 18027, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_359 :
    m9t08_07bba_evBoxOk 6 ⟨18027, 18539, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_360 :
    m9t08_07bba_evBoxOk 6 ⟨18539, 19051, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_361 :
    m9t08_07bba_evBoxOk 6 ⟨19051, 19563, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_362 :
    m9t08_07bba_evBoxOk 6 ⟨19563, 20075, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_363 :
    m9t08_07bba_evBoxOk 6 ⟨20075, 20587, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_364 :
    m9t08_07bba_evBoxOk 6 ⟨20587, 21099, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_365 :
    m9t08_07bba_evBoxOk 6 ⟨21099, 21611, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_366 :
    m9t08_07bba_evBoxOk 6 ⟨21611, 22123, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_367 :
    m9t08_07bba_evBoxOk 6 ⟨22123, 23147, 512, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_368 :
    m9t08_07bba_evBoxOk 6 ⟨23147, 24171, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_369 :
    m9t08_07bba_evBoxOk 6 ⟨24171, 25195, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_370 :
    m9t08_07bba_evBoxOk 6 ⟨25195, 26219, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_371 :
    m9t08_07bba_evBoxOk 6 ⟨26219, 27243, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_372 :
    m9t08_07bba_evBoxOk 6 ⟨27243, 28267, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_373 :
    m9t08_07bba_evBoxOk 6 ⟨28267, 29291, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_374 :
    m9t08_07bba_evBoxOk 6 ⟨29291, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      4123 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      7 1 (m9t08_07bba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_59 <|
  hr
private theorem m9t08_07bba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      4463 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      4123 512 (m9t08_07bba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_119 <|
  hr
private theorem m9t08_07bba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      5295 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      4463 512 (m9t08_07bba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_179 <|
  hr
private theorem m9t08_07bba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      5707 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      5295 512 (m9t08_07bba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_239 <|
  hr
private theorem m9t08_07bba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      6891 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      5707 512 (m9t08_07bba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_299 <|
  hr
private theorem m9t08_07bba_ev6_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      18539 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      6891 512 (m9t08_07bba_ev6_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_359 <|
  hr
private theorem m9t08_07bba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      18539 512 m9t08_07bba_ev6_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_ev6_374 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t08_07bba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_m11 m9t08_07bba_m12 m9t08_07bba_m22
      m9t08_07bba_m11Col m9t08_07bba_m12Col m9t08_07bba_m22Col
      m9t08_07bba_hsI m9t08_07bba_hσI m9t08_07bba_heI
      6 60 1
      7 1 m9t08_07bba_ev6_boxes = true :=
  m9t08_07bba_ev6_ok_s0 <|
  m9t08_07bba_ev6_ok_s1 <|
  m9t08_07bba_ev6_ok_s2 <|
  m9t08_07bba_ev6_ok_s3 <|
  m9t08_07bba_ev6_ok_s4 <|
  m9t08_07bba_ev6_ok_s5 <|
  m9t08_07bba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
