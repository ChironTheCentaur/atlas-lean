/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06C03bCore

/-!
# Mixed Even Chunk 3 for `[0.516969,0.517]x[1.396437,1.3965]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t06c_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06c_03b_ev6_0 :
    m9t06c_03b_evBoxOk 6 ⟨3584, 3585, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_1 :
    m9t06c_03b_evBoxOk 6 ⟨3585, 3587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_2 :
    m9t06c_03b_evBoxOk 6 ⟨3587, 3591, 512, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_3 :
    m9t06c_03b_evBoxOk 6 ⟨3591, 3593, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_4 :
    m9t06c_03b_evBoxOk 6 ⟨3593, 3595, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_5 :
    m9t06c_03b_evBoxOk 6 ⟨3595, 3597, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_6 :
    m9t06c_03b_evBoxOk 6 ⟨3597, 3599, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_7 :
    m9t06c_03b_evBoxOk 6 ⟨3599, 3600, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_8 :
    m9t06c_03b_evBoxOk 6 ⟨3600, 3601, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_9 :
    m9t06c_03b_evBoxOk 6 ⟨3601, 3602, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_10 :
    m9t06c_03b_evBoxOk 6 ⟨3602, 3603, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_11 :
    m9t06c_03b_evBoxOk 6 ⟨3603, 3605, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_12 :
    m9t06c_03b_evBoxOk 6 ⟨3605, 3607, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_13 :
    m9t06c_03b_evBoxOk 6 ⟨3607, 3609, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_14 :
    m9t06c_03b_evBoxOk 6 ⟨3609, 3613, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_15 :
    m9t06c_03b_evBoxOk 6 ⟨3613, 3617, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_16 :
    m9t06c_03b_evBoxOk 6 ⟨3617, 3621, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_17 :
    m9t06c_03b_evBoxOk 6 ⟨3621, 3625, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_18 :
    m9t06c_03b_evBoxOk 6 ⟨3625, 3633, 512, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_19 :
    m9t06c_03b_evBoxOk 6 ⟨3633, 3641, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_20 :
    m9t06c_03b_evBoxOk 6 ⟨3641, 3649, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_21 :
    m9t06c_03b_evBoxOk 6 ⟨3649, 3657, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_22 :
    m9t06c_03b_evBoxOk 6 ⟨3657, 3665, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_23 :
    m9t06c_03b_evBoxOk 6 ⟨3665, 3673, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_24 :
    m9t06c_03b_evBoxOk 6 ⟨3673, 3681, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_25 :
    m9t06c_03b_evBoxOk 6 ⟨3681, 3689, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_26 :
    m9t06c_03b_evBoxOk 6 ⟨3689, 3697, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_27 :
    m9t06c_03b_evBoxOk 6 ⟨3697, 3705, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_28 :
    m9t06c_03b_evBoxOk 6 ⟨3705, 3713, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_29 :
    m9t06c_03b_evBoxOk 6 ⟨3713, 3721, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_30 :
    m9t06c_03b_evBoxOk 6 ⟨3721, 3729, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_31 :
    m9t06c_03b_evBoxOk 6 ⟨3729, 3745, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_32 :
    m9t06c_03b_evBoxOk 6 ⟨3745, 3761, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_33 :
    m9t06c_03b_evBoxOk 6 ⟨3761, 3777, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_34 :
    m9t06c_03b_evBoxOk 6 ⟨3777, 3793, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_35 :
    m9t06c_03b_evBoxOk 6 ⟨3793, 3809, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_36 :
    m9t06c_03b_evBoxOk 6 ⟨3809, 3825, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_37 :
    m9t06c_03b_evBoxOk 6 ⟨3825, 3841, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_38 :
    m9t06c_03b_evBoxOk 6 ⟨3841, 3857, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_39 :
    m9t06c_03b_evBoxOk 6 ⟨3857, 3873, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_40 :
    m9t06c_03b_evBoxOk 6 ⟨3873, 3889, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_41 :
    m9t06c_03b_evBoxOk 6 ⟨3889, 3905, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_42 :
    m9t06c_03b_evBoxOk 6 ⟨3905, 3921, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_43 :
    m9t06c_03b_evBoxOk 6 ⟨3921, 3937, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_44 :
    m9t06c_03b_evBoxOk 6 ⟨3937, 3953, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_45 :
    m9t06c_03b_evBoxOk 6 ⟨3953, 3969, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_46 :
    m9t06c_03b_evBoxOk 6 ⟨3969, 3985, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_47 :
    m9t06c_03b_evBoxOk 6 ⟨3985, 4001, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_48 :
    m9t06c_03b_evBoxOk 6 ⟨4001, 4017, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_49 :
    m9t06c_03b_evBoxOk 6 ⟨4017, 4033, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_50 :
    m9t06c_03b_evBoxOk 6 ⟨4033, 4049, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_51 :
    m9t06c_03b_evBoxOk 6 ⟨4049, 4065, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_52 :
    m9t06c_03b_evBoxOk 6 ⟨4065, 4081, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_53 :
    m9t06c_03b_evBoxOk 6 ⟨4081, 4097, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_54 :
    m9t06c_03b_evBoxOk 6 ⟨4097, 4105, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_55 :
    m9t06c_03b_evBoxOk 6 ⟨4105, 4113, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_56 :
    m9t06c_03b_evBoxOk 6 ⟨4113, 4121, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_57 :
    m9t06c_03b_evBoxOk 6 ⟨4121, 4129, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_58 :
    m9t06c_03b_evBoxOk 6 ⟨4129, 4137, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_59 :
    m9t06c_03b_evBoxOk 6 ⟨4137, 4145, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_60 :
    m9t06c_03b_evBoxOk 6 ⟨4145, 4153, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_61 :
    m9t06c_03b_evBoxOk 6 ⟨4153, 4161, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_62 :
    m9t06c_03b_evBoxOk 6 ⟨4161, 4169, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_63 :
    m9t06c_03b_evBoxOk 6 ⟨4169, 4177, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_64 :
    m9t06c_03b_evBoxOk 6 ⟨4177, 4185, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_65 :
    m9t06c_03b_evBoxOk 6 ⟨4185, 4193, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_66 :
    m9t06c_03b_evBoxOk 6 ⟨4193, 4201, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_67 :
    m9t06c_03b_evBoxOk 6 ⟨4201, 4209, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_68 :
    m9t06c_03b_evBoxOk 6 ⟨4209, 4217, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_69 :
    m9t06c_03b_evBoxOk 6 ⟨4217, 4225, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_70 :
    m9t06c_03b_evBoxOk 6 ⟨4225, 4233, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_71 :
    m9t06c_03b_evBoxOk 6 ⟨4233, 4241, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_72 :
    m9t06c_03b_evBoxOk 6 ⟨4241, 4249, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_73 :
    m9t06c_03b_evBoxOk 6 ⟨4249, 4257, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_74 :
    m9t06c_03b_evBoxOk 6 ⟨4257, 4265, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_75 :
    m9t06c_03b_evBoxOk 6 ⟨4265, 4273, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_76 :
    m9t06c_03b_evBoxOk 6 ⟨4273, 4281, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_77 :
    m9t06c_03b_evBoxOk 6 ⟨4281, 4289, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_78 :
    m9t06c_03b_evBoxOk 6 ⟨4289, 4297, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_79 :
    m9t06c_03b_evBoxOk 6 ⟨4297, 4305, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_80 :
    m9t06c_03b_evBoxOk 6 ⟨4305, 4313, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_81 :
    m9t06c_03b_evBoxOk 6 ⟨4313, 4321, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_82 :
    m9t06c_03b_evBoxOk 6 ⟨4321, 4329, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_83 :
    m9t06c_03b_evBoxOk 6 ⟨4329, 4337, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_84 :
    m9t06c_03b_evBoxOk 6 ⟨4337, 4341, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_85 :
    m9t06c_03b_evBoxOk 6 ⟨4341, 4345, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_86 :
    m9t06c_03b_evBoxOk 6 ⟨4345, 4349, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_87 :
    m9t06c_03b_evBoxOk 6 ⟨4349, 4353, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_88 :
    m9t06c_03b_evBoxOk 6 ⟨4353, 4357, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_89 :
    m9t06c_03b_evBoxOk 6 ⟨4357, 4361, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_90 :
    m9t06c_03b_evBoxOk 6 ⟨4361, 4365, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_91 :
    m9t06c_03b_evBoxOk 6 ⟨4365, 4369, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_92 :
    m9t06c_03b_evBoxOk 6 ⟨4369, 4373, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_93 :
    m9t06c_03b_evBoxOk 6 ⟨4373, 4377, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_94 :
    m9t06c_03b_evBoxOk 6 ⟨4377, 4381, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_95 :
    m9t06c_03b_evBoxOk 6 ⟨4381, 4385, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_96 :
    m9t06c_03b_evBoxOk 6 ⟨4385, 4393, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_97 :
    m9t06c_03b_evBoxOk 6 ⟨4393, 4401, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_98 :
    m9t06c_03b_evBoxOk 6 ⟨4401, 4409, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_99 :
    m9t06c_03b_evBoxOk 6 ⟨4409, 4417, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_100 :
    m9t06c_03b_evBoxOk 6 ⟨4417, 4425, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_101 :
    m9t06c_03b_evBoxOk 6 ⟨4425, 4433, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_102 :
    m9t06c_03b_evBoxOk 6 ⟨4433, 4441, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_103 :
    m9t06c_03b_evBoxOk 6 ⟨4441, 4449, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_104 :
    m9t06c_03b_evBoxOk 6 ⟨4449, 4457, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_105 :
    m9t06c_03b_evBoxOk 6 ⟨4457, 4465, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_106 :
    m9t06c_03b_evBoxOk 6 ⟨4465, 4473, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_107 :
    m9t06c_03b_evBoxOk 6 ⟨4473, 4481, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_108 :
    m9t06c_03b_evBoxOk 6 ⟨4481, 4489, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_109 :
    m9t06c_03b_evBoxOk 6 ⟨4489, 4497, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_110 :
    m9t06c_03b_evBoxOk 6 ⟨4497, 4505, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_111 :
    m9t06c_03b_evBoxOk 6 ⟨4505, 4513, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_112 :
    m9t06c_03b_evBoxOk 6 ⟨4513, 4521, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_113 :
    m9t06c_03b_evBoxOk 6 ⟨4521, 4529, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_114 :
    m9t06c_03b_evBoxOk 6 ⟨4529, 4537, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_115 :
    m9t06c_03b_evBoxOk 6 ⟨4537, 4545, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_116 :
    m9t06c_03b_evBoxOk 6 ⟨4545, 4553, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_117 :
    m9t06c_03b_evBoxOk 6 ⟨4553, 4561, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_118 :
    m9t06c_03b_evBoxOk 6 ⟨4561, 4569, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_119 :
    m9t06c_03b_evBoxOk 6 ⟨4569, 4577, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_120 :
    m9t06c_03b_evBoxOk 6 ⟨4577, 4593, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_121 :
    m9t06c_03b_evBoxOk 6 ⟨4593, 4609, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_122 :
    m9t06c_03b_evBoxOk 6 ⟨4609, 4625, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_123 :
    m9t06c_03b_evBoxOk 6 ⟨4625, 4641, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_124 :
    m9t06c_03b_evBoxOk 6 ⟨4641, 4657, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_125 :
    m9t06c_03b_evBoxOk 6 ⟨4657, 4673, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_126 :
    m9t06c_03b_evBoxOk 6 ⟨4673, 4689, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_127 :
    m9t06c_03b_evBoxOk 6 ⟨4689, 4705, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_128 :
    m9t06c_03b_evBoxOk 6 ⟨4705, 4721, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_129 :
    m9t06c_03b_evBoxOk 6 ⟨4721, 4737, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_130 :
    m9t06c_03b_evBoxOk 6 ⟨4737, 4753, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_131 :
    m9t06c_03b_evBoxOk 6 ⟨4753, 4769, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_132 :
    m9t06c_03b_evBoxOk 6 ⟨4769, 4785, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_133 :
    m9t06c_03b_evBoxOk 6 ⟨4785, 4801, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_134 :
    m9t06c_03b_evBoxOk 6 ⟨4801, 4817, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_135 :
    m9t06c_03b_evBoxOk 6 ⟨4817, 4833, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_136 :
    m9t06c_03b_evBoxOk 6 ⟨4833, 4849, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_137 :
    m9t06c_03b_evBoxOk 6 ⟨4849, 4865, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_138 :
    m9t06c_03b_evBoxOk 6 ⟨4865, 4881, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_139 :
    m9t06c_03b_evBoxOk 6 ⟨4881, 4897, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_140 :
    m9t06c_03b_evBoxOk 6 ⟨4897, 4913, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_141 :
    m9t06c_03b_evBoxOk 6 ⟨4913, 4929, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_142 :
    m9t06c_03b_evBoxOk 6 ⟨4929, 4945, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_143 :
    m9t06c_03b_evBoxOk 6 ⟨4945, 4961, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_144 :
    m9t06c_03b_evBoxOk 6 ⟨4961, 4977, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_145 :
    m9t06c_03b_evBoxOk 6 ⟨4977, 4993, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_146 :
    m9t06c_03b_evBoxOk 6 ⟨4993, 5009, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_147 :
    m9t06c_03b_evBoxOk 6 ⟨5009, 5025, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_148 :
    m9t06c_03b_evBoxOk 6 ⟨5025, 5041, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_149 :
    m9t06c_03b_evBoxOk 6 ⟨5041, 5057, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_150 :
    m9t06c_03b_evBoxOk 6 ⟨5057, 5073, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_151 :
    m9t06c_03b_evBoxOk 6 ⟨5073, 5089, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_152 :
    m9t06c_03b_evBoxOk 6 ⟨5089, 5105, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_153 :
    m9t06c_03b_evBoxOk 6 ⟨5105, 5121, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_154 :
    m9t06c_03b_evBoxOk 6 ⟨5121, 5137, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_155 :
    m9t06c_03b_evBoxOk 6 ⟨5137, 5153, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_156 :
    m9t06c_03b_evBoxOk 6 ⟨5153, 5169, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_157 :
    m9t06c_03b_evBoxOk 6 ⟨5169, 5185, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_158 :
    m9t06c_03b_evBoxOk 6 ⟨5185, 5193, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_159 :
    m9t06c_03b_evBoxOk 6 ⟨5193, 5201, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_160 :
    m9t06c_03b_evBoxOk 6 ⟨5201, 5209, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_161 :
    m9t06c_03b_evBoxOk 6 ⟨5209, 5217, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_162 :
    m9t06c_03b_evBoxOk 6 ⟨5217, 5225, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_163 :
    m9t06c_03b_evBoxOk 6 ⟨5225, 5233, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_164 :
    m9t06c_03b_evBoxOk 6 ⟨5233, 5241, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_165 :
    m9t06c_03b_evBoxOk 6 ⟨5241, 5249, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_166 :
    m9t06c_03b_evBoxOk 6 ⟨5249, 5257, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_167 :
    m9t06c_03b_evBoxOk 6 ⟨5257, 5265, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_168 :
    m9t06c_03b_evBoxOk 6 ⟨5265, 5273, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_169 :
    m9t06c_03b_evBoxOk 6 ⟨5273, 5281, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_170 :
    m9t06c_03b_evBoxOk 6 ⟨5281, 5289, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_171 :
    m9t06c_03b_evBoxOk 6 ⟨5289, 5297, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_172 :
    m9t06c_03b_evBoxOk 6 ⟨5297, 5305, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_173 :
    m9t06c_03b_evBoxOk 6 ⟨5305, 5313, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_174 :
    m9t06c_03b_evBoxOk 6 ⟨5313, 5321, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_175 :
    m9t06c_03b_evBoxOk 6 ⟨5321, 5329, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_176 :
    m9t06c_03b_evBoxOk 6 ⟨5329, 5337, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_177 :
    m9t06c_03b_evBoxOk 6 ⟨5337, 5345, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_178 :
    m9t06c_03b_evBoxOk 6 ⟨5345, 5349, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_179 :
    m9t06c_03b_evBoxOk 6 ⟨5349, 5353, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_180 :
    m9t06c_03b_evBoxOk 6 ⟨5353, 5357, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_181 :
    m9t06c_03b_evBoxOk 6 ⟨5357, 5361, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_182 :
    m9t06c_03b_evBoxOk 6 ⟨5361, 5365, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_183 :
    m9t06c_03b_evBoxOk 6 ⟨5365, 5369, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_184 :
    m9t06c_03b_evBoxOk 6 ⟨5369, 5373, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_185 :
    m9t06c_03b_evBoxOk 6 ⟨5373, 5377, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_186 :
    m9t06c_03b_evBoxOk 6 ⟨5377, 5381, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_187 :
    m9t06c_03b_evBoxOk 6 ⟨5381, 5385, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_188 :
    m9t06c_03b_evBoxOk 6 ⟨5385, 5389, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_189 :
    m9t06c_03b_evBoxOk 6 ⟨5389, 5393, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_190 :
    m9t06c_03b_evBoxOk 6 ⟨5393, 5397, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_191 :
    m9t06c_03b_evBoxOk 6 ⟨5397, 5401, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_192 :
    m9t06c_03b_evBoxOk 6 ⟨5401, 5405, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_193 :
    m9t06c_03b_evBoxOk 6 ⟨5405, 5409, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_194 :
    m9t06c_03b_evBoxOk 6 ⟨5409, 5413, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_195 :
    m9t06c_03b_evBoxOk 6 ⟨5413, 5417, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_196 :
    m9t06c_03b_evBoxOk 6 ⟨5417, 5421, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_197 :
    m9t06c_03b_evBoxOk 6 ⟨5421, 5425, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_198 :
    m9t06c_03b_evBoxOk 6 ⟨5425, 5429, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_199 :
    m9t06c_03b_evBoxOk 6 ⟨5429, 5433, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_200 :
    m9t06c_03b_evBoxOk 6 ⟨5433, 5437, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_201 :
    m9t06c_03b_evBoxOk 6 ⟨5437, 5441, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_202 :
    m9t06c_03b_evBoxOk 6 ⟨5441, 5445, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_203 :
    m9t06c_03b_evBoxOk 6 ⟨5445, 5449, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_204 :
    m9t06c_03b_evBoxOk 6 ⟨5449, 5453, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_205 :
    m9t06c_03b_evBoxOk 6 ⟨5453, 5457, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_206 :
    m9t06c_03b_evBoxOk 6 ⟨5457, 5461, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_207 :
    m9t06c_03b_evBoxOk 6 ⟨5461, 5465, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_208 :
    m9t06c_03b_evBoxOk 6 ⟨5465, 5469, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_209 :
    m9t06c_03b_evBoxOk 6 ⟨5469, 5473, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_210 :
    m9t06c_03b_evBoxOk 6 ⟨5473, 5477, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_211 :
    m9t06c_03b_evBoxOk 6 ⟨5477, 5481, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_212 :
    m9t06c_03b_evBoxOk 6 ⟨5481, 5485, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_213 :
    m9t06c_03b_evBoxOk 6 ⟨5485, 5489, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_214 :
    m9t06c_03b_evBoxOk 6 ⟨5489, 5497, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_215 :
    m9t06c_03b_evBoxOk 6 ⟨5497, 5505, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_216 :
    m9t06c_03b_evBoxOk 6 ⟨5505, 5513, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_217 :
    m9t06c_03b_evBoxOk 6 ⟨5513, 5521, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_218 :
    m9t06c_03b_evBoxOk 6 ⟨5521, 5529, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_219 :
    m9t06c_03b_evBoxOk 6 ⟨5529, 5537, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_220 :
    m9t06c_03b_evBoxOk 6 ⟨5537, 5545, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_221 :
    m9t06c_03b_evBoxOk 6 ⟨5545, 5553, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_222 :
    m9t06c_03b_evBoxOk 6 ⟨5553, 5561, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_223 :
    m9t06c_03b_evBoxOk 6 ⟨5561, 5569, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_224 :
    m9t06c_03b_evBoxOk 6 ⟨5569, 5577, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_225 :
    m9t06c_03b_evBoxOk 6 ⟨5577, 5585, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_226 :
    m9t06c_03b_evBoxOk 6 ⟨5585, 5593, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_227 :
    m9t06c_03b_evBoxOk 6 ⟨5593, 5601, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_228 :
    m9t06c_03b_evBoxOk 6 ⟨5601, 5609, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_229 :
    m9t06c_03b_evBoxOk 6 ⟨5609, 5617, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_230 :
    m9t06c_03b_evBoxOk 6 ⟨5617, 5625, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_231 :
    m9t06c_03b_evBoxOk 6 ⟨5625, 5633, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_232 :
    m9t06c_03b_evBoxOk 6 ⟨5633, 5641, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_233 :
    m9t06c_03b_evBoxOk 6 ⟨5641, 5649, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_234 :
    m9t06c_03b_evBoxOk 6 ⟨5649, 5657, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_235 :
    m9t06c_03b_evBoxOk 6 ⟨5657, 5673, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_236 :
    m9t06c_03b_evBoxOk 6 ⟨5673, 5689, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_237 :
    m9t06c_03b_evBoxOk 6 ⟨5689, 5705, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_238 :
    m9t06c_03b_evBoxOk 6 ⟨5705, 5721, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_239 :
    m9t06c_03b_evBoxOk 6 ⟨5721, 5737, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_240 :
    m9t06c_03b_evBoxOk 6 ⟨5737, 5753, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_241 :
    m9t06c_03b_evBoxOk 6 ⟨5753, 5769, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_242 :
    m9t06c_03b_evBoxOk 6 ⟨5769, 5785, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_243 :
    m9t06c_03b_evBoxOk 6 ⟨5785, 5801, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_244 :
    m9t06c_03b_evBoxOk 6 ⟨5801, 5817, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_245 :
    m9t06c_03b_evBoxOk 6 ⟨5817, 5833, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_246 :
    m9t06c_03b_evBoxOk 6 ⟨5833, 5849, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_247 :
    m9t06c_03b_evBoxOk 6 ⟨5849, 5865, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_248 :
    m9t06c_03b_evBoxOk 6 ⟨5865, 5881, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_249 :
    m9t06c_03b_evBoxOk 6 ⟨5881, 5897, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_250 :
    m9t06c_03b_evBoxOk 6 ⟨5897, 5913, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_251 :
    m9t06c_03b_evBoxOk 6 ⟨5913, 5929, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_252 :
    m9t06c_03b_evBoxOk 6 ⟨5929, 5945, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_253 :
    m9t06c_03b_evBoxOk 6 ⟨5945, 5961, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_254 :
    m9t06c_03b_evBoxOk 6 ⟨5961, 5977, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_255 :
    m9t06c_03b_evBoxOk 6 ⟨5977, 5993, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_256 :
    m9t06c_03b_evBoxOk 6 ⟨5993, 6009, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_257 :
    m9t06c_03b_evBoxOk 6 ⟨6009, 6025, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_258 :
    m9t06c_03b_evBoxOk 6 ⟨6025, 6041, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_259 :
    m9t06c_03b_evBoxOk 6 ⟨6041, 6057, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_260 :
    m9t06c_03b_evBoxOk 6 ⟨6057, 6073, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_261 :
    m9t06c_03b_evBoxOk 6 ⟨6073, 6089, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_262 :
    m9t06c_03b_evBoxOk 6 ⟨6089, 6105, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_263 :
    m9t06c_03b_evBoxOk 6 ⟨6105, 6121, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_264 :
    m9t06c_03b_evBoxOk 6 ⟨6121, 6137, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_265 :
    m9t06c_03b_evBoxOk 6 ⟨6137, 6153, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_266 :
    m9t06c_03b_evBoxOk 6 ⟨6153, 6169, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_267 :
    m9t06c_03b_evBoxOk 6 ⟨6169, 6201, 512, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_268 :
    m9t06c_03b_evBoxOk 6 ⟨6201, 6233, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_269 :
    m9t06c_03b_evBoxOk 6 ⟨6233, 6265, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_270 :
    m9t06c_03b_evBoxOk 6 ⟨6265, 6297, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_271 :
    m9t06c_03b_evBoxOk 6 ⟨6297, 6329, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_272 :
    m9t06c_03b_evBoxOk 6 ⟨6329, 6361, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_273 :
    m9t06c_03b_evBoxOk 6 ⟨6361, 6393, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_274 :
    m9t06c_03b_evBoxOk 6 ⟨6393, 6425, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_275 :
    m9t06c_03b_evBoxOk 6 ⟨6425, 6457, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_276 :
    m9t06c_03b_evBoxOk 6 ⟨6457, 6489, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_277 :
    m9t06c_03b_evBoxOk 6 ⟨6489, 6521, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_278 :
    m9t06c_03b_evBoxOk 6 ⟨6521, 6553, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_279 :
    m9t06c_03b_evBoxOk 6 ⟨6553, 6585, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_280 :
    m9t06c_03b_evBoxOk 6 ⟨6585, 6617, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_281 :
    m9t06c_03b_evBoxOk 6 ⟨6617, 6649, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_282 :
    m9t06c_03b_evBoxOk 6 ⟨6649, 6681, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_283 :
    m9t06c_03b_evBoxOk 6 ⟨6681, 6713, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_284 :
    m9t06c_03b_evBoxOk 6 ⟨6713, 6745, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_285 :
    m9t06c_03b_evBoxOk 6 ⟨6745, 6777, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_286 :
    m9t06c_03b_evBoxOk 6 ⟨6777, 6809, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_287 :
    m9t06c_03b_evBoxOk 6 ⟨6809, 6841, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_288 :
    m9t06c_03b_evBoxOk 6 ⟨6841, 6873, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_289 :
    m9t06c_03b_evBoxOk 6 ⟨6873, 6905, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_290 :
    m9t06c_03b_evBoxOk 6 ⟨6905, 6937, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_291 :
    m9t06c_03b_evBoxOk 6 ⟨6937, 6969, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_292 :
    m9t06c_03b_evBoxOk 6 ⟨6969, 7001, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_293 :
    m9t06c_03b_evBoxOk 6 ⟨7001, 7033, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_294 :
    m9t06c_03b_evBoxOk 6 ⟨7033, 7065, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_295 :
    m9t06c_03b_evBoxOk 6 ⟨7065, 7097, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_296 :
    m9t06c_03b_evBoxOk 6 ⟨7097, 7129, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_297 :
    m9t06c_03b_evBoxOk 6 ⟨7129, 7161, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_298 :
    m9t06c_03b_evBoxOk 6 ⟨7161, 7193, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_299 :
    m9t06c_03b_evBoxOk 6 ⟨7193, 7225, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_300 :
    m9t06c_03b_evBoxOk 6 ⟨7225, 7289, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_301 :
    m9t06c_03b_evBoxOk 6 ⟨7289, 7353, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_302 :
    m9t06c_03b_evBoxOk 6 ⟨7353, 7417, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_303 :
    m9t06c_03b_evBoxOk 6 ⟨7417, 7481, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_304 :
    m9t06c_03b_evBoxOk 6 ⟨7481, 7545, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_305 :
    m9t06c_03b_evBoxOk 6 ⟨7545, 7609, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_306 :
    m9t06c_03b_evBoxOk 6 ⟨7609, 7673, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_307 :
    m9t06c_03b_evBoxOk 6 ⟨7673, 7737, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_308 :
    m9t06c_03b_evBoxOk 6 ⟨7737, 7801, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_309 :
    m9t06c_03b_evBoxOk 6 ⟨7801, 7865, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_310 :
    m9t06c_03b_evBoxOk 6 ⟨7865, 7929, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_311 :
    m9t06c_03b_evBoxOk 6 ⟨7929, 7993, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_312 :
    m9t06c_03b_evBoxOk 6 ⟨7993, 8057, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_313 :
    m9t06c_03b_evBoxOk 6 ⟨8057, 8121, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_314 :
    m9t06c_03b_evBoxOk 6 ⟨8121, 8185, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_315 :
    m9t06c_03b_evBoxOk 6 ⟨8185, 8249, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_316 :
    m9t06c_03b_evBoxOk 6 ⟨8249, 8313, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_317 :
    m9t06c_03b_evBoxOk 6 ⟨8313, 8377, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_318 :
    m9t06c_03b_evBoxOk 6 ⟨8377, 8441, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_319 :
    m9t06c_03b_evBoxOk 6 ⟨8441, 8505, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_320 :
    m9t06c_03b_evBoxOk 6 ⟨8505, 8569, 512, 16, 5, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_321 :
    m9t06c_03b_evBoxOk 6 ⟨8569, 8697, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_322 :
    m9t06c_03b_evBoxOk 6 ⟨8697, 8825, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_323 :
    m9t06c_03b_evBoxOk 6 ⟨8825, 8953, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_324 :
    m9t06c_03b_evBoxOk 6 ⟨8953, 9081, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_325 :
    m9t06c_03b_evBoxOk 6 ⟨9081, 9209, 512, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_326 :
    m9t06c_03b_evBoxOk 6 ⟨9209, 9337, 512, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_327 :
    m9t06c_03b_evBoxOk 6 ⟨9337, 9465, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_328 :
    m9t06c_03b_evBoxOk 6 ⟨9465, 9593, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_329 :
    m9t06c_03b_evBoxOk 6 ⟨9593, 9721, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_330 :
    m9t06c_03b_evBoxOk 6 ⟨9721, 9849, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_331 :
    m9t06c_03b_evBoxOk 6 ⟨9849, 9977, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_332 :
    m9t06c_03b_evBoxOk 6 ⟨9977, 10105, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_333 :
    m9t06c_03b_evBoxOk 6 ⟨10105, 10233, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_334 :
    m9t06c_03b_evBoxOk 6 ⟨10233, 10361, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_335 :
    m9t06c_03b_evBoxOk 6 ⟨10361, 10489, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_336 :
    m9t06c_03b_evBoxOk 6 ⟨10489, 10617, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_337 :
    m9t06c_03b_evBoxOk 6 ⟨10617, 10745, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_338 :
    m9t06c_03b_evBoxOk 6 ⟨10745, 11001, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_339 :
    m9t06c_03b_evBoxOk 6 ⟨11001, 11257, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_340 :
    m9t06c_03b_evBoxOk 6 ⟨11257, 11513, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_341 :
    m9t06c_03b_evBoxOk 6 ⟨11513, 11769, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_342 :
    m9t06c_03b_evBoxOk 6 ⟨11769, 12025, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_343 :
    m9t06c_03b_evBoxOk 6 ⟨12025, 12281, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_344 :
    m9t06c_03b_evBoxOk 6 ⟨12281, 12537, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_345 :
    m9t06c_03b_evBoxOk 6 ⟨12537, 12793, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_346 :
    m9t06c_03b_evBoxOk 6 ⟨12793, 13049, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_347 :
    m9t06c_03b_evBoxOk 6 ⟨13049, 13305, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_348 :
    m9t06c_03b_evBoxOk 6 ⟨13305, 13561, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_349 :
    m9t06c_03b_evBoxOk 6 ⟨13561, 13817, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_350 :
    m9t06c_03b_evBoxOk 6 ⟨13817, 14073, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_351 :
    m9t06c_03b_evBoxOk 6 ⟨14073, 14329, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_352 :
    m9t06c_03b_evBoxOk 6 ⟨14329, 14585, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_353 :
    m9t06c_03b_evBoxOk 6 ⟨14585, 15097, 512, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_354 :
    m9t06c_03b_evBoxOk 6 ⟨15097, 15609, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_355 :
    m9t06c_03b_evBoxOk 6 ⟨15609, 16121, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_356 :
    m9t06c_03b_evBoxOk 6 ⟨16121, 16633, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_357 :
    m9t06c_03b_evBoxOk 6 ⟨16633, 17145, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_358 :
    m9t06c_03b_evBoxOk 6 ⟨17145, 17657, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_359 :
    m9t06c_03b_evBoxOk 6 ⟨17657, 18169, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_360 :
    m9t06c_03b_evBoxOk 6 ⟨18169, 18681, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_361 :
    m9t06c_03b_evBoxOk 6 ⟨18681, 19193, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_362 :
    m9t06c_03b_evBoxOk 6 ⟨19193, 19705, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_363 :
    m9t06c_03b_evBoxOk 6 ⟨19705, 20217, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_364 :
    m9t06c_03b_evBoxOk 6 ⟨20217, 20729, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_365 :
    m9t06c_03b_evBoxOk 6 ⟨20729, 21241, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_366 :
    m9t06c_03b_evBoxOk 6 ⟨21241, 21753, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_367 :
    m9t06c_03b_evBoxOk 6 ⟨21753, 22265, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_368 :
    m9t06c_03b_evBoxOk 6 ⟨22265, 22777, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_369 :
    m9t06c_03b_evBoxOk 6 ⟨22777, 23289, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_370 :
    m9t06c_03b_evBoxOk 6 ⟨23289, 24313, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_371 :
    m9t06c_03b_evBoxOk 6 ⟨24313, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      4145 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      7 1 (m9t06c_03b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_59 <|
  hr
private theorem m9t06c_03b_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      4577 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      4145 512 (m9t06c_03b_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_119 <|
  hr
private theorem m9t06c_03b_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      5353 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      4577 512 (m9t06c_03b_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_179 <|
  hr
private theorem m9t06c_03b_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      5737 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      5353 512 (m9t06c_03b_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_239 <|
  hr
private theorem m9t06c_03b_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      7225 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      5737 512 (m9t06c_03b_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_299 <|
  hr
private theorem m9t06c_03b_ev6_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      18169 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      7225 512 (m9t06c_03b_ev6_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_359 <|
  hr
private theorem m9t06c_03b_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      18169 512 m9t06c_03b_ev6_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_ev6_371 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t06c_03b_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_m11 m9t06c_03b_m12 m9t06c_03b_m22
      m9t06c_03b_m11Col m9t06c_03b_m12Col m9t06c_03b_m22Col
      m9t06c_03b_hsI m9t06c_03b_hσI m9t06c_03b_heI
      6 48 1
      7 1 m9t06c_03b_ev6_boxes = true :=
  m9t06c_03b_ev6_ok_s0 <|
  m9t06c_03b_ev6_ok_s1 <|
  m9t06c_03b_ev6_ok_s2 <|
  m9t06c_03b_ev6_ok_s3 <|
  m9t06c_03b_ev6_ok_s4 <|
  m9t06c_03b_ev6_ok_s5 <|
  m9t06c_03b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
