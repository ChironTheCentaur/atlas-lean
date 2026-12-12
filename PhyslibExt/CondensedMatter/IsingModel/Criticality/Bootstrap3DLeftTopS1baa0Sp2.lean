/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Core

/-!
# Single Spin Chunk 2 for `[0.5015, 0.5016875] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS1baa0` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa0_sp6_0 :
    ltS1baa0_boxOk 6 ⟨3584, 3585, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_1 :
    ltS1baa0_boxOk 6 ⟨3585, 3586, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_2 :
    ltS1baa0_boxOk 6 ⟨3586, 3587, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_3 :
    ltS1baa0_boxOk 6 ⟨3587, 3588, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_4 :
    ltS1baa0_boxOk 6 ⟨3588, 3589, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_5 :
    ltS1baa0_boxOk 6 ⟨3589, 3590, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_6 :
    ltS1baa0_boxOk 6 ⟨3590, 3591, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_7 :
    ltS1baa0_boxOk 6 ⟨3591, 3593, 512, 32, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_8 :
    ltS1baa0_boxOk 6 ⟨3593, 3595, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_9 :
    ltS1baa0_boxOk 6 ⟨3595, 3597, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_10 :
    ltS1baa0_boxOk 6 ⟨3597, 3599, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_11 :
    ltS1baa0_boxOk 6 ⟨3599, 3601, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_12 :
    ltS1baa0_boxOk 6 ⟨3601, 3603, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_13 :
    ltS1baa0_boxOk 6 ⟨3603, 3605, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_14 :
    ltS1baa0_boxOk 6 ⟨3605, 3609, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_15 :
    ltS1baa0_boxOk 6 ⟨3609, 3613, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_16 :
    ltS1baa0_boxOk 6 ⟨3613, 3617, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_17 :
    ltS1baa0_boxOk 6 ⟨3617, 3621, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_18 :
    ltS1baa0_boxOk 6 ⟨3621, 3625, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_19 :
    ltS1baa0_boxOk 6 ⟨3625, 3629, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_20 :
    ltS1baa0_boxOk 6 ⟨3629, 3633, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_21 :
    ltS1baa0_boxOk 6 ⟨3633, 3637, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_22 :
    ltS1baa0_boxOk 6 ⟨3637, 3641, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_23 :
    ltS1baa0_boxOk 6 ⟨3641, 3649, 512, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_24 :
    ltS1baa0_boxOk 6 ⟨3649, 3657, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_25 :
    ltS1baa0_boxOk 6 ⟨3657, 3665, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_26 :
    ltS1baa0_boxOk 6 ⟨3665, 3673, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_27 :
    ltS1baa0_boxOk 6 ⟨3673, 3681, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_28 :
    ltS1baa0_boxOk 6 ⟨3681, 3689, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_29 :
    ltS1baa0_boxOk 6 ⟨3689, 3697, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_30 :
    ltS1baa0_boxOk 6 ⟨3697, 3705, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_31 :
    ltS1baa0_boxOk 6 ⟨3705, 3713, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_32 :
    ltS1baa0_boxOk 6 ⟨3713, 3721, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_33 :
    ltS1baa0_boxOk 6 ⟨3721, 3729, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_34 :
    ltS1baa0_boxOk 6 ⟨3729, 3737, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_35 :
    ltS1baa0_boxOk 6 ⟨3737, 3745, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_36 :
    ltS1baa0_boxOk 6 ⟨3745, 3753, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_37 :
    ltS1baa0_boxOk 6 ⟨3753, 3761, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_38 :
    ltS1baa0_boxOk 6 ⟨3761, 3777, 512, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_39 :
    ltS1baa0_boxOk 6 ⟨3777, 3793, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_40 :
    ltS1baa0_boxOk 6 ⟨3793, 3809, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_41 :
    ltS1baa0_boxOk 6 ⟨3809, 3825, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_42 :
    ltS1baa0_boxOk 6 ⟨3825, 3841, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_43 :
    ltS1baa0_boxOk 6 ⟨3841, 3857, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_44 :
    ltS1baa0_boxOk 6 ⟨3857, 3873, 512, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_45 :
    ltS1baa0_boxOk 6 ⟨3873, 3889, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_46 :
    ltS1baa0_boxOk 6 ⟨3889, 3905, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_47 :
    ltS1baa0_boxOk 6 ⟨3905, 3921, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_48 :
    ltS1baa0_boxOk 6 ⟨3921, 3937, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_49 :
    ltS1baa0_boxOk 6 ⟨3937, 3953, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_50 :
    ltS1baa0_boxOk 6 ⟨3953, 3969, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_51 :
    ltS1baa0_boxOk 6 ⟨3969, 3985, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_52 :
    ltS1baa0_boxOk 6 ⟨3985, 4001, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_53 :
    ltS1baa0_boxOk 6 ⟨4001, 4017, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_54 :
    ltS1baa0_boxOk 6 ⟨4017, 4033, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_55 :
    ltS1baa0_boxOk 6 ⟨4033, 4049, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_56 :
    ltS1baa0_boxOk 6 ⟨4049, 4065, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_57 :
    ltS1baa0_boxOk 6 ⟨4065, 4081, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_58 :
    ltS1baa0_boxOk 6 ⟨4081, 4097, 512, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_59 :
    ltS1baa0_boxOk 6 ⟨4097, 4113, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_60 :
    ltS1baa0_boxOk 6 ⟨4113, 4129, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_61 :
    ltS1baa0_boxOk 6 ⟨4129, 4145, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_62 :
    ltS1baa0_boxOk 6 ⟨4145, 4161, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_63 :
    ltS1baa0_boxOk 6 ⟨4161, 4177, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_64 :
    ltS1baa0_boxOk 6 ⟨4177, 4193, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_65 :
    ltS1baa0_boxOk 6 ⟨4193, 4209, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_66 :
    ltS1baa0_boxOk 6 ⟨4209, 4225, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_67 :
    ltS1baa0_boxOk 6 ⟨4225, 4241, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_68 :
    ltS1baa0_boxOk 6 ⟨4241, 4257, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_69 :
    ltS1baa0_boxOk 6 ⟨4257, 4273, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_70 :
    ltS1baa0_boxOk 6 ⟨4273, 4289, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_71 :
    ltS1baa0_boxOk 6 ⟨4289, 4305, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_72 :
    ltS1baa0_boxOk 6 ⟨4305, 4321, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_73 :
    ltS1baa0_boxOk 6 ⟨4321, 4337, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_74 :
    ltS1baa0_boxOk 6 ⟨4337, 4353, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_75 :
    ltS1baa0_boxOk 6 ⟨4353, 4369, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_76 :
    ltS1baa0_boxOk 6 ⟨4369, 4385, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_77 :
    ltS1baa0_boxOk 6 ⟨4385, 4401, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_78 :
    ltS1baa0_boxOk 6 ⟨4401, 4417, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_79 :
    ltS1baa0_boxOk 6 ⟨4417, 4433, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_80 :
    ltS1baa0_boxOk 6 ⟨4433, 4449, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_81 :
    ltS1baa0_boxOk 6 ⟨4449, 4465, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_82 :
    ltS1baa0_boxOk 6 ⟨4465, 4481, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_83 :
    ltS1baa0_boxOk 6 ⟨4481, 4497, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_84 :
    ltS1baa0_boxOk 6 ⟨4497, 4513, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_85 :
    ltS1baa0_boxOk 6 ⟨4513, 4529, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_86 :
    ltS1baa0_boxOk 6 ⟨4529, 4545, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_87 :
    ltS1baa0_boxOk 6 ⟨4545, 4561, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_88 :
    ltS1baa0_boxOk 6 ⟨4561, 4577, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_89 :
    ltS1baa0_boxOk 6 ⟨4577, 4593, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_90 :
    ltS1baa0_boxOk 6 ⟨4593, 4609, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_91 :
    ltS1baa0_boxOk 6 ⟨4609, 4625, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_92 :
    ltS1baa0_boxOk 6 ⟨4625, 4641, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_93 :
    ltS1baa0_boxOk 6 ⟨4641, 4657, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_94 :
    ltS1baa0_boxOk 6 ⟨4657, 4673, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_95 :
    ltS1baa0_boxOk 6 ⟨4673, 4689, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_96 :
    ltS1baa0_boxOk 6 ⟨4689, 4705, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_97 :
    ltS1baa0_boxOk 6 ⟨4705, 4721, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_98 :
    ltS1baa0_boxOk 6 ⟨4721, 4737, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_99 :
    ltS1baa0_boxOk 6 ⟨4737, 4753, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_100 :
    ltS1baa0_boxOk 6 ⟨4753, 4769, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_101 :
    ltS1baa0_boxOk 6 ⟨4769, 4785, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_102 :
    ltS1baa0_boxOk 6 ⟨4785, 4801, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_103 :
    ltS1baa0_boxOk 6 ⟨4801, 4817, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_104 :
    ltS1baa0_boxOk 6 ⟨4817, 4825, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_105 :
    ltS1baa0_boxOk 6 ⟨4825, 4833, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_106 :
    ltS1baa0_boxOk 6 ⟨4833, 4841, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_107 :
    ltS1baa0_boxOk 6 ⟨4841, 4849, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_108 :
    ltS1baa0_boxOk 6 ⟨4849, 4857, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_109 :
    ltS1baa0_boxOk 6 ⟨4857, 4865, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_110 :
    ltS1baa0_boxOk 6 ⟨4865, 4873, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_111 :
    ltS1baa0_boxOk 6 ⟨4873, 4881, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_112 :
    ltS1baa0_boxOk 6 ⟨4881, 4889, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_113 :
    ltS1baa0_boxOk 6 ⟨4889, 4897, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_114 :
    ltS1baa0_boxOk 6 ⟨4897, 4905, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_115 :
    ltS1baa0_boxOk 6 ⟨4905, 4913, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_116 :
    ltS1baa0_boxOk 6 ⟨4913, 4921, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_117 :
    ltS1baa0_boxOk 6 ⟨4921, 4929, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_118 :
    ltS1baa0_boxOk 6 ⟨4929, 4937, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_119 :
    ltS1baa0_boxOk 6 ⟨4937, 4945, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_120 :
    ltS1baa0_boxOk 6 ⟨4945, 4953, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_121 :
    ltS1baa0_boxOk 6 ⟨4953, 4961, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_122 :
    ltS1baa0_boxOk 6 ⟨4961, 4969, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_123 :
    ltS1baa0_boxOk 6 ⟨4969, 4977, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_124 :
    ltS1baa0_boxOk 6 ⟨4977, 4985, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_125 :
    ltS1baa0_boxOk 6 ⟨4985, 4993, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_126 :
    ltS1baa0_boxOk 6 ⟨4993, 5001, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_127 :
    ltS1baa0_boxOk 6 ⟨5001, 5009, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_128 :
    ltS1baa0_boxOk 6 ⟨5009, 5017, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_129 :
    ltS1baa0_boxOk 6 ⟨5017, 5025, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_130 :
    ltS1baa0_boxOk 6 ⟨5025, 5033, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_131 :
    ltS1baa0_boxOk 6 ⟨5033, 5041, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_132 :
    ltS1baa0_boxOk 6 ⟨5041, 5049, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_133 :
    ltS1baa0_boxOk 6 ⟨5049, 5057, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_134 :
    ltS1baa0_boxOk 6 ⟨5057, 5065, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_135 :
    ltS1baa0_boxOk 6 ⟨5065, 5073, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_136 :
    ltS1baa0_boxOk 6 ⟨5073, 5081, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_137 :
    ltS1baa0_boxOk 6 ⟨5081, 5089, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_138 :
    ltS1baa0_boxOk 6 ⟨5089, 5097, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_139 :
    ltS1baa0_boxOk 6 ⟨5097, 5105, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_140 :
    ltS1baa0_boxOk 6 ⟨5105, 5113, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_141 :
    ltS1baa0_boxOk 6 ⟨5113, 5121, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_142 :
    ltS1baa0_boxOk 6 ⟨5121, 5137, 512, 30, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_143 :
    ltS1baa0_boxOk 6 ⟨5137, 5153, 512, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_144 :
    ltS1baa0_boxOk 6 ⟨5153, 5169, 512, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_145 :
    ltS1baa0_boxOk 6 ⟨5169, 5185, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_146 :
    ltS1baa0_boxOk 6 ⟨5185, 5201, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_147 :
    ltS1baa0_boxOk 6 ⟨5201, 5217, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_148 :
    ltS1baa0_boxOk 6 ⟨5217, 5233, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_149 :
    ltS1baa0_boxOk 6 ⟨5233, 5249, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_150 :
    ltS1baa0_boxOk 6 ⟨5249, 5265, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_151 :
    ltS1baa0_boxOk 6 ⟨5265, 5281, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_152 :
    ltS1baa0_boxOk 6 ⟨5281, 5297, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_153 :
    ltS1baa0_boxOk 6 ⟨5297, 5313, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_154 :
    ltS1baa0_boxOk 6 ⟨5313, 5329, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_155 :
    ltS1baa0_boxOk 6 ⟨5329, 5345, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_156 :
    ltS1baa0_boxOk 6 ⟨5345, 5361, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_157 :
    ltS1baa0_boxOk 6 ⟨5361, 5393, 512, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_158 :
    ltS1baa0_boxOk 6 ⟨5393, 5425, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_159 :
    ltS1baa0_boxOk 6 ⟨5425, 5457, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_160 :
    ltS1baa0_boxOk 6 ⟨5457, 5489, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_161 :
    ltS1baa0_boxOk 6 ⟨5489, 5521, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_162 :
    ltS1baa0_boxOk 6 ⟨5521, 5553, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_163 :
    ltS1baa0_boxOk 6 ⟨5553, 5585, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_164 :
    ltS1baa0_boxOk 6 ⟨5585, 5617, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_165 :
    ltS1baa0_boxOk 6 ⟨5617, 5649, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_166 :
    ltS1baa0_boxOk 6 ⟨5649, 5681, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_167 :
    ltS1baa0_boxOk 6 ⟨5681, 5713, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_168 :
    ltS1baa0_boxOk 6 ⟨5713, 5745, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_169 :
    ltS1baa0_boxOk 6 ⟨5745, 5777, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_170 :
    ltS1baa0_boxOk 6 ⟨5777, 5809, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_171 :
    ltS1baa0_boxOk 6 ⟨5809, 5841, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_172 :
    ltS1baa0_boxOk 6 ⟨5841, 5905, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_173 :
    ltS1baa0_boxOk 6 ⟨5905, 5969, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_174 :
    ltS1baa0_boxOk 6 ⟨5969, 6033, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_175 :
    ltS1baa0_boxOk 6 ⟨6033, 6097, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_176 :
    ltS1baa0_boxOk 6 ⟨6097, 6161, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_177 :
    ltS1baa0_boxOk 6 ⟨6161, 6225, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_178 :
    ltS1baa0_boxOk 6 ⟨6225, 6289, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_179 :
    ltS1baa0_boxOk 6 ⟨6289, 6353, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_180 :
    ltS1baa0_boxOk 6 ⟨6353, 6417, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_181 :
    ltS1baa0_boxOk 6 ⟨6417, 6481, 512, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_182 :
    ltS1baa0_boxOk 6 ⟨6481, 6545, 512, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_183 :
    ltS1baa0_boxOk 6 ⟨6545, 6609, 512, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_184 :
    ltS1baa0_boxOk 6 ⟨6609, 6673, 512, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_185 :
    ltS1baa0_boxOk 6 ⟨6673, 6737, 512, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_186 :
    ltS1baa0_boxOk 6 ⟨6737, 6801, 512, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_187 :
    ltS1baa0_boxOk 6 ⟨6801, 6929, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_188 :
    ltS1baa0_boxOk 6 ⟨6929, 7057, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_189 :
    ltS1baa0_boxOk 6 ⟨7057, 7185, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_190 :
    ltS1baa0_boxOk 6 ⟨7185, 7313, 512, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_191 :
    ltS1baa0_boxOk 6 ⟨7313, 7441, 512, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_192 :
    ltS1baa0_boxOk 6 ⟨7441, 7569, 512, 28, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_193 :
    ltS1baa0_boxOk 6 ⟨7569, 7697, 512, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_194 :
    ltS1baa0_boxOk 6 ⟨7697, 7825, 512, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_195 :
    ltS1baa0_boxOk 6 ⟨7825, 7953, 512, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_196 :
    ltS1baa0_boxOk 6 ⟨7953, 8081, 512, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_197 :
    ltS1baa0_boxOk 6 ⟨8081, 8209, 512, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_198 :
    ltS1baa0_boxOk 6 ⟨8209, 8337, 512, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_199 :
    ltS1baa0_boxOk 6 ⟨8337, 8465, 512, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_200 :
    ltS1baa0_boxOk 6 ⟨8465, 8721, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_201 :
    ltS1baa0_boxOk 6 ⟨8721, 8977, 512, 27, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_202 :
    ltS1baa0_boxOk 6 ⟨8977, 9233, 512, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_203 :
    ltS1baa0_boxOk 6 ⟨9233, 9489, 512, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_204 :
    ltS1baa0_boxOk 6 ⟨9489, 9745, 512, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_205 :
    ltS1baa0_boxOk 6 ⟨9745, 10001, 512, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_206 :
    ltS1baa0_boxOk 6 ⟨10001, 10257, 512, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_207 :
    ltS1baa0_boxOk 6 ⟨10257, 10513, 512, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_208 :
    ltS1baa0_boxOk 6 ⟨10513, 10769, 512, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_209 :
    ltS1baa0_boxOk 6 ⟨10769, 11025, 512, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_210 :
    ltS1baa0_boxOk 6 ⟨11025, 11281, 512, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_211 :
    ltS1baa0_boxOk 6 ⟨11281, 11537, 512, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_212 :
    ltS1baa0_boxOk 6 ⟨11537, 11793, 512, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_213 :
    ltS1baa0_boxOk 6 ⟨11793, 12305, 512, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_214 :
    ltS1baa0_boxOk 6 ⟨12305, 12817, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_215 :
    ltS1baa0_boxOk 6 ⟨12817, 13329, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_216 :
    ltS1baa0_boxOk 6 ⟨13329, 13841, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_217 :
    ltS1baa0_boxOk 6 ⟨13841, 14353, 512, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_218 :
    ltS1baa0_boxOk 6 ⟨14353, 14865, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_219 :
    ltS1baa0_boxOk 6 ⟨14865, 15377, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_220 :
    ltS1baa0_boxOk 6 ⟨15377, 15889, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_221 :
    ltS1baa0_boxOk 6 ⟨15889, 16401, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_222 :
    ltS1baa0_boxOk 6 ⟨16401, 16913, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_223 :
    ltS1baa0_boxOk 6 ⟨16913, 17425, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_224 :
    ltS1baa0_boxOk 6 ⟨17425, 18449, 512, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_225 :
    ltS1baa0_boxOk 6 ⟨18449, 19473, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_226 :
    ltS1baa0_boxOk 6 ⟨19473, 20497, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_227 :
    ltS1baa0_boxOk 6 ⟨20497, 21521, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_228 :
    ltS1baa0_boxOk 6 ⟨21521, 22545, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_229 :
    ltS1baa0_boxOk 6 ⟨22545, 23569, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_230 :
    ltS1baa0_boxOk 6 ⟨23569, 24593, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_231 :
    ltS1baa0_boxOk 6 ⟨24593, 25617, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_232 :
    ltS1baa0_boxOk 6 ⟨25617, 26641, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_233 :
    ltS1baa0_boxOk 6 ⟨26641, 27665, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_234 :
    ltS1baa0_boxOk 6 ⟨27665, 28689, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_235 :
    ltS1baa0_boxOk 6 ⟨28689, 29713, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_236 :
    ltS1baa0_boxOk 6 ⟨29713, 31761, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_237 :
    ltS1baa0_boxOk 6 ⟨63522, 67601, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_238 :
    ltS1baa0_boxOk 6 ⟨67601, 71680, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      6 70 1
      4113 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      6 70 1
      7 1 (ltS1baa0_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_59 <|
  hr
private theorem ltS1baa0_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      6 70 1
      4945 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      6 70 1
      4113 512 (ltS1baa0_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_119 <|
  hr
private theorem ltS1baa0_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      6 70 1
      6353 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      6 70 1
      4945 512 (ltS1baa0_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_179 <|
  hr
private theorem ltS1baa0_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      6 70 1
      6353 512 ltS1baa0_sp6_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp6_238 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1baa0_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      6 70 1
      7 1 ltS1baa0_sp6_boxes = true :=
  ltS1baa0_sp6_ok_s0 <|
  ltS1baa0_sp6_ok_s1 <|
  ltS1baa0_sp6_ok_s2 <|
  ltS1baa0_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
