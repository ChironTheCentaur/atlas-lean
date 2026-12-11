/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103bbCore

/-!
# Mixed Even Chunk 3 for `[0.518225,0.5184]x[1.394,1.3945]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6p1_03bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1_03bb_ev6_0 :
    b6p1_03bb_evBoxOk 6 ⟨3584, 3585, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_1 :
    b6p1_03bb_evBoxOk 6 ⟨3585, 3587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_2 :
    b6p1_03bb_evBoxOk 6 ⟨3587, 3589, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_3 :
    b6p1_03bb_evBoxOk 6 ⟨3589, 3593, 512, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_4 :
    b6p1_03bb_evBoxOk 6 ⟨3593, 3597, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_5 :
    b6p1_03bb_evBoxOk 6 ⟨3597, 3601, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_6 :
    b6p1_03bb_evBoxOk 6 ⟨3601, 3605, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_7 :
    b6p1_03bb_evBoxOk 6 ⟨3605, 3609, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_8 :
    b6p1_03bb_evBoxOk 6 ⟨3609, 3617, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_9 :
    b6p1_03bb_evBoxOk 6 ⟨3617, 3625, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_10 :
    b6p1_03bb_evBoxOk 6 ⟨3625, 3633, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_11 :
    b6p1_03bb_evBoxOk 6 ⟨3633, 3641, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_12 :
    b6p1_03bb_evBoxOk 6 ⟨3641, 3649, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_13 :
    b6p1_03bb_evBoxOk 6 ⟨3649, 3657, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_14 :
    b6p1_03bb_evBoxOk 6 ⟨3657, 3665, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_15 :
    b6p1_03bb_evBoxOk 6 ⟨3665, 3681, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_16 :
    b6p1_03bb_evBoxOk 6 ⟨3681, 3697, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_17 :
    b6p1_03bb_evBoxOk 6 ⟨3697, 3713, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_18 :
    b6p1_03bb_evBoxOk 6 ⟨3713, 3729, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_19 :
    b6p1_03bb_evBoxOk 6 ⟨3729, 3745, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_20 :
    b6p1_03bb_evBoxOk 6 ⟨3745, 3761, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_21 :
    b6p1_03bb_evBoxOk 6 ⟨3761, 3777, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_22 :
    b6p1_03bb_evBoxOk 6 ⟨3777, 3793, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_23 :
    b6p1_03bb_evBoxOk 6 ⟨3793, 3809, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_24 :
    b6p1_03bb_evBoxOk 6 ⟨3809, 3825, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_25 :
    b6p1_03bb_evBoxOk 6 ⟨3825, 3841, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_26 :
    b6p1_03bb_evBoxOk 6 ⟨3841, 3857, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_27 :
    b6p1_03bb_evBoxOk 6 ⟨3857, 3873, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_28 :
    b6p1_03bb_evBoxOk 6 ⟨3873, 3889, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_29 :
    b6p1_03bb_evBoxOk 6 ⟨3889, 3905, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_30 :
    b6p1_03bb_evBoxOk 6 ⟨3905, 3921, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_31 :
    b6p1_03bb_evBoxOk 6 ⟨3921, 3937, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_32 :
    b6p1_03bb_evBoxOk 6 ⟨3937, 3953, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_33 :
    b6p1_03bb_evBoxOk 6 ⟨3953, 3969, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_34 :
    b6p1_03bb_evBoxOk 6 ⟨3969, 3985, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_35 :
    b6p1_03bb_evBoxOk 6 ⟨3985, 4001, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_36 :
    b6p1_03bb_evBoxOk 6 ⟨4001, 4017, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_37 :
    b6p1_03bb_evBoxOk 6 ⟨4017, 4033, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_38 :
    b6p1_03bb_evBoxOk 6 ⟨4033, 4049, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_39 :
    b6p1_03bb_evBoxOk 6 ⟨4049, 4065, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_40 :
    b6p1_03bb_evBoxOk 6 ⟨4065, 4081, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_41 :
    b6p1_03bb_evBoxOk 6 ⟨4081, 4097, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_42 :
    b6p1_03bb_evBoxOk 6 ⟨4097, 4113, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_43 :
    b6p1_03bb_evBoxOk 6 ⟨4113, 4129, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_44 :
    b6p1_03bb_evBoxOk 6 ⟨4129, 4145, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_45 :
    b6p1_03bb_evBoxOk 6 ⟨4145, 4161, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_46 :
    b6p1_03bb_evBoxOk 6 ⟨4161, 4177, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_47 :
    b6p1_03bb_evBoxOk 6 ⟨4177, 4193, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_48 :
    b6p1_03bb_evBoxOk 6 ⟨4193, 4209, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_49 :
    b6p1_03bb_evBoxOk 6 ⟨4209, 4225, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_50 :
    b6p1_03bb_evBoxOk 6 ⟨4225, 4241, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_51 :
    b6p1_03bb_evBoxOk 6 ⟨4241, 4257, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_52 :
    b6p1_03bb_evBoxOk 6 ⟨4257, 4273, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_53 :
    b6p1_03bb_evBoxOk 6 ⟨4273, 4289, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_54 :
    b6p1_03bb_evBoxOk 6 ⟨4289, 4305, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_55 :
    b6p1_03bb_evBoxOk 6 ⟨4305, 4321, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_56 :
    b6p1_03bb_evBoxOk 6 ⟨4321, 4337, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_57 :
    b6p1_03bb_evBoxOk 6 ⟨4337, 4353, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_58 :
    b6p1_03bb_evBoxOk 6 ⟨4353, 4369, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_59 :
    b6p1_03bb_evBoxOk 6 ⟨4369, 4385, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_60 :
    b6p1_03bb_evBoxOk 6 ⟨4385, 4401, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_61 :
    b6p1_03bb_evBoxOk 6 ⟨4401, 4417, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_62 :
    b6p1_03bb_evBoxOk 6 ⟨4417, 4433, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_63 :
    b6p1_03bb_evBoxOk 6 ⟨4433, 4449, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_64 :
    b6p1_03bb_evBoxOk 6 ⟨4449, 4465, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_65 :
    b6p1_03bb_evBoxOk 6 ⟨4465, 4481, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_66 :
    b6p1_03bb_evBoxOk 6 ⟨4481, 4497, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_67 :
    b6p1_03bb_evBoxOk 6 ⟨4497, 4513, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_68 :
    b6p1_03bb_evBoxOk 6 ⟨4513, 4529, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_69 :
    b6p1_03bb_evBoxOk 6 ⟨4529, 4545, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_70 :
    b6p1_03bb_evBoxOk 6 ⟨4545, 4561, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_71 :
    b6p1_03bb_evBoxOk 6 ⟨4561, 4577, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_72 :
    b6p1_03bb_evBoxOk 6 ⟨4577, 4593, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_73 :
    b6p1_03bb_evBoxOk 6 ⟨4593, 4609, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_74 :
    b6p1_03bb_evBoxOk 6 ⟨4609, 4625, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_75 :
    b6p1_03bb_evBoxOk 6 ⟨4625, 4641, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_76 :
    b6p1_03bb_evBoxOk 6 ⟨4641, 4657, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_77 :
    b6p1_03bb_evBoxOk 6 ⟨4657, 4673, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_78 :
    b6p1_03bb_evBoxOk 6 ⟨4673, 4689, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_79 :
    b6p1_03bb_evBoxOk 6 ⟨4689, 4705, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_80 :
    b6p1_03bb_evBoxOk 6 ⟨4705, 4721, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_81 :
    b6p1_03bb_evBoxOk 6 ⟨4721, 4737, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_82 :
    b6p1_03bb_evBoxOk 6 ⟨4737, 4753, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_83 :
    b6p1_03bb_evBoxOk 6 ⟨4753, 4769, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_84 :
    b6p1_03bb_evBoxOk 6 ⟨4769, 4785, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_85 :
    b6p1_03bb_evBoxOk 6 ⟨4785, 4801, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_86 :
    b6p1_03bb_evBoxOk 6 ⟨4801, 4817, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_87 :
    b6p1_03bb_evBoxOk 6 ⟨4817, 4833, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_88 :
    b6p1_03bb_evBoxOk 6 ⟨4833, 4849, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_89 :
    b6p1_03bb_evBoxOk 6 ⟨4849, 4865, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_90 :
    b6p1_03bb_evBoxOk 6 ⟨4865, 4881, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_91 :
    b6p1_03bb_evBoxOk 6 ⟨4881, 4897, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_92 :
    b6p1_03bb_evBoxOk 6 ⟨4897, 4913, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_93 :
    b6p1_03bb_evBoxOk 6 ⟨4913, 4929, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_94 :
    b6p1_03bb_evBoxOk 6 ⟨4929, 4945, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_95 :
    b6p1_03bb_evBoxOk 6 ⟨4945, 4961, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_96 :
    b6p1_03bb_evBoxOk 6 ⟨4961, 4977, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_97 :
    b6p1_03bb_evBoxOk 6 ⟨4977, 4993, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_98 :
    b6p1_03bb_evBoxOk 6 ⟨4993, 5009, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_99 :
    b6p1_03bb_evBoxOk 6 ⟨5009, 5025, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_100 :
    b6p1_03bb_evBoxOk 6 ⟨5025, 5041, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_101 :
    b6p1_03bb_evBoxOk 6 ⟨5041, 5057, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_102 :
    b6p1_03bb_evBoxOk 6 ⟨5057, 5073, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_103 :
    b6p1_03bb_evBoxOk 6 ⟨5073, 5081, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_104 :
    b6p1_03bb_evBoxOk 6 ⟨5081, 5089, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_105 :
    b6p1_03bb_evBoxOk 6 ⟨5089, 5097, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_106 :
    b6p1_03bb_evBoxOk 6 ⟨5097, 5105, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_107 :
    b6p1_03bb_evBoxOk 6 ⟨5105, 5113, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_108 :
    b6p1_03bb_evBoxOk 6 ⟨5113, 5121, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_109 :
    b6p1_03bb_evBoxOk 6 ⟨5121, 5129, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_110 :
    b6p1_03bb_evBoxOk 6 ⟨5129, 5137, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_111 :
    b6p1_03bb_evBoxOk 6 ⟨5137, 5145, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_112 :
    b6p1_03bb_evBoxOk 6 ⟨5145, 5153, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_113 :
    b6p1_03bb_evBoxOk 6 ⟨5153, 5161, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_114 :
    b6p1_03bb_evBoxOk 6 ⟨5161, 5169, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_115 :
    b6p1_03bb_evBoxOk 6 ⟨5169, 5177, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_116 :
    b6p1_03bb_evBoxOk 6 ⟨5177, 5185, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_117 :
    b6p1_03bb_evBoxOk 6 ⟨5185, 5193, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_118 :
    b6p1_03bb_evBoxOk 6 ⟨5193, 5201, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_119 :
    b6p1_03bb_evBoxOk 6 ⟨5201, 5209, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_120 :
    b6p1_03bb_evBoxOk 6 ⟨5209, 5217, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_121 :
    b6p1_03bb_evBoxOk 6 ⟨5217, 5225, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_122 :
    b6p1_03bb_evBoxOk 6 ⟨5225, 5233, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_123 :
    b6p1_03bb_evBoxOk 6 ⟨5233, 5241, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_124 :
    b6p1_03bb_evBoxOk 6 ⟨5241, 5249, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_125 :
    b6p1_03bb_evBoxOk 6 ⟨5249, 5257, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_126 :
    b6p1_03bb_evBoxOk 6 ⟨5257, 5265, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_127 :
    b6p1_03bb_evBoxOk 6 ⟨5265, 5273, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_128 :
    b6p1_03bb_evBoxOk 6 ⟨5273, 5281, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_129 :
    b6p1_03bb_evBoxOk 6 ⟨5281, 5289, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_130 :
    b6p1_03bb_evBoxOk 6 ⟨5289, 5297, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_131 :
    b6p1_03bb_evBoxOk 6 ⟨5297, 5305, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_132 :
    b6p1_03bb_evBoxOk 6 ⟨5305, 5313, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_133 :
    b6p1_03bb_evBoxOk 6 ⟨5313, 5321, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_134 :
    b6p1_03bb_evBoxOk 6 ⟨5321, 5329, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_135 :
    b6p1_03bb_evBoxOk 6 ⟨5329, 5337, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_136 :
    b6p1_03bb_evBoxOk 6 ⟨5337, 5345, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_137 :
    b6p1_03bb_evBoxOk 6 ⟨5345, 5353, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_138 :
    b6p1_03bb_evBoxOk 6 ⟨5353, 5361, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_139 :
    b6p1_03bb_evBoxOk 6 ⟨5361, 5369, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_140 :
    b6p1_03bb_evBoxOk 6 ⟨5369, 5377, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_141 :
    b6p1_03bb_evBoxOk 6 ⟨5377, 5385, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_142 :
    b6p1_03bb_evBoxOk 6 ⟨5385, 5393, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_143 :
    b6p1_03bb_evBoxOk 6 ⟨5393, 5401, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_144 :
    b6p1_03bb_evBoxOk 6 ⟨5401, 5409, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_145 :
    b6p1_03bb_evBoxOk 6 ⟨5409, 5417, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_146 :
    b6p1_03bb_evBoxOk 6 ⟨5417, 5425, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_147 :
    b6p1_03bb_evBoxOk 6 ⟨5425, 5433, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_148 :
    b6p1_03bb_evBoxOk 6 ⟨5433, 5441, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_149 :
    b6p1_03bb_evBoxOk 6 ⟨5441, 5449, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_150 :
    b6p1_03bb_evBoxOk 6 ⟨5449, 5465, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_151 :
    b6p1_03bb_evBoxOk 6 ⟨5465, 5481, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_152 :
    b6p1_03bb_evBoxOk 6 ⟨5481, 5497, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_153 :
    b6p1_03bb_evBoxOk 6 ⟨5497, 5513, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_154 :
    b6p1_03bb_evBoxOk 6 ⟨5513, 5529, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_155 :
    b6p1_03bb_evBoxOk 6 ⟨5529, 5545, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_156 :
    b6p1_03bb_evBoxOk 6 ⟨5545, 5561, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_157 :
    b6p1_03bb_evBoxOk 6 ⟨5561, 5577, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_158 :
    b6p1_03bb_evBoxOk 6 ⟨5577, 5593, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_159 :
    b6p1_03bb_evBoxOk 6 ⟨5593, 5609, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_160 :
    b6p1_03bb_evBoxOk 6 ⟨5609, 5625, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_161 :
    b6p1_03bb_evBoxOk 6 ⟨5625, 5641, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_162 :
    b6p1_03bb_evBoxOk 6 ⟨5641, 5657, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_163 :
    b6p1_03bb_evBoxOk 6 ⟨5657, 5673, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_164 :
    b6p1_03bb_evBoxOk 6 ⟨5673, 5689, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_165 :
    b6p1_03bb_evBoxOk 6 ⟨5689, 5705, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_166 :
    b6p1_03bb_evBoxOk 6 ⟨5705, 5721, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_167 :
    b6p1_03bb_evBoxOk 6 ⟨5721, 5737, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_168 :
    b6p1_03bb_evBoxOk 6 ⟨5737, 5753, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_169 :
    b6p1_03bb_evBoxOk 6 ⟨5753, 5769, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_170 :
    b6p1_03bb_evBoxOk 6 ⟨5769, 5785, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_171 :
    b6p1_03bb_evBoxOk 6 ⟨5785, 5801, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_172 :
    b6p1_03bb_evBoxOk 6 ⟨5801, 5817, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_173 :
    b6p1_03bb_evBoxOk 6 ⟨5817, 5849, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_174 :
    b6p1_03bb_evBoxOk 6 ⟨5849, 5881, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_175 :
    b6p1_03bb_evBoxOk 6 ⟨5881, 5913, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_176 :
    b6p1_03bb_evBoxOk 6 ⟨5913, 5945, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_177 :
    b6p1_03bb_evBoxOk 6 ⟨5945, 5977, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_178 :
    b6p1_03bb_evBoxOk 6 ⟨5977, 6009, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_179 :
    b6p1_03bb_evBoxOk 6 ⟨6009, 6041, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_180 :
    b6p1_03bb_evBoxOk 6 ⟨6041, 6073, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_181 :
    b6p1_03bb_evBoxOk 6 ⟨6073, 6105, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_182 :
    b6p1_03bb_evBoxOk 6 ⟨6105, 6137, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_183 :
    b6p1_03bb_evBoxOk 6 ⟨6137, 6169, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_184 :
    b6p1_03bb_evBoxOk 6 ⟨6169, 6201, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_185 :
    b6p1_03bb_evBoxOk 6 ⟨6201, 6233, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_186 :
    b6p1_03bb_evBoxOk 6 ⟨6233, 6265, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_187 :
    b6p1_03bb_evBoxOk 6 ⟨6265, 6297, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_188 :
    b6p1_03bb_evBoxOk 6 ⟨6297, 6329, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_189 :
    b6p1_03bb_evBoxOk 6 ⟨6329, 6361, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_190 :
    b6p1_03bb_evBoxOk 6 ⟨6361, 6393, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_191 :
    b6p1_03bb_evBoxOk 6 ⟨6393, 6425, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_192 :
    b6p1_03bb_evBoxOk 6 ⟨6425, 6457, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_193 :
    b6p1_03bb_evBoxOk 6 ⟨6457, 6489, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_194 :
    b6p1_03bb_evBoxOk 6 ⟨6489, 6521, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_195 :
    b6p1_03bb_evBoxOk 6 ⟨6521, 6553, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_196 :
    b6p1_03bb_evBoxOk 6 ⟨6553, 6585, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_197 :
    b6p1_03bb_evBoxOk 6 ⟨6585, 6617, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_198 :
    b6p1_03bb_evBoxOk 6 ⟨6617, 6681, 512, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_199 :
    b6p1_03bb_evBoxOk 6 ⟨6681, 6745, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_200 :
    b6p1_03bb_evBoxOk 6 ⟨6745, 6809, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_201 :
    b6p1_03bb_evBoxOk 6 ⟨6809, 6873, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_202 :
    b6p1_03bb_evBoxOk 6 ⟨6873, 6937, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_203 :
    b6p1_03bb_evBoxOk 6 ⟨6937, 7001, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_204 :
    b6p1_03bb_evBoxOk 6 ⟨7001, 7065, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_205 :
    b6p1_03bb_evBoxOk 6 ⟨7065, 7129, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_206 :
    b6p1_03bb_evBoxOk 6 ⟨7129, 7193, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_207 :
    b6p1_03bb_evBoxOk 6 ⟨7193, 7257, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_208 :
    b6p1_03bb_evBoxOk 6 ⟨7257, 7321, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_209 :
    b6p1_03bb_evBoxOk 6 ⟨7321, 7385, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_210 :
    b6p1_03bb_evBoxOk 6 ⟨7385, 7449, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_211 :
    b6p1_03bb_evBoxOk 6 ⟨7449, 7513, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_212 :
    b6p1_03bb_evBoxOk 6 ⟨7513, 7577, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_213 :
    b6p1_03bb_evBoxOk 6 ⟨7577, 7641, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_214 :
    b6p1_03bb_evBoxOk 6 ⟨7641, 7705, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_215 :
    b6p1_03bb_evBoxOk 6 ⟨7705, 7769, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_216 :
    b6p1_03bb_evBoxOk 6 ⟨7769, 7833, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_217 :
    b6p1_03bb_evBoxOk 6 ⟨7833, 7897, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_218 :
    b6p1_03bb_evBoxOk 6 ⟨7897, 7961, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_219 :
    b6p1_03bb_evBoxOk 6 ⟨7961, 8025, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_220 :
    b6p1_03bb_evBoxOk 6 ⟨8025, 8089, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_221 :
    b6p1_03bb_evBoxOk 6 ⟨8089, 8217, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_222 :
    b6p1_03bb_evBoxOk 6 ⟨8217, 8345, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_223 :
    b6p1_03bb_evBoxOk 6 ⟨8345, 8473, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_224 :
    b6p1_03bb_evBoxOk 6 ⟨8473, 8601, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_225 :
    b6p1_03bb_evBoxOk 6 ⟨8601, 8729, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_226 :
    b6p1_03bb_evBoxOk 6 ⟨8729, 8857, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_227 :
    b6p1_03bb_evBoxOk 6 ⟨8857, 8985, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_228 :
    b6p1_03bb_evBoxOk 6 ⟨8985, 9113, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_229 :
    b6p1_03bb_evBoxOk 6 ⟨9113, 9241, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_230 :
    b6p1_03bb_evBoxOk 6 ⟨9241, 9369, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_231 :
    b6p1_03bb_evBoxOk 6 ⟨9369, 9497, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_232 :
    b6p1_03bb_evBoxOk 6 ⟨9497, 9625, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_233 :
    b6p1_03bb_evBoxOk 6 ⟨9625, 9753, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_234 :
    b6p1_03bb_evBoxOk 6 ⟨9753, 9881, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_235 :
    b6p1_03bb_evBoxOk 6 ⟨9881, 10009, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_236 :
    b6p1_03bb_evBoxOk 6 ⟨10009, 10137, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_237 :
    b6p1_03bb_evBoxOk 6 ⟨10137, 10265, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_238 :
    b6p1_03bb_evBoxOk 6 ⟨10265, 10393, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_239 :
    b6p1_03bb_evBoxOk 6 ⟨10393, 10521, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_240 :
    b6p1_03bb_evBoxOk 6 ⟨10521, 10649, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_241 :
    b6p1_03bb_evBoxOk 6 ⟨10649, 10905, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_242 :
    b6p1_03bb_evBoxOk 6 ⟨10905, 11161, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_243 :
    b6p1_03bb_evBoxOk 6 ⟨11161, 11417, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_244 :
    b6p1_03bb_evBoxOk 6 ⟨11417, 11673, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_245 :
    b6p1_03bb_evBoxOk 6 ⟨11673, 11929, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_246 :
    b6p1_03bb_evBoxOk 6 ⟨11929, 12185, 512, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_247 :
    b6p1_03bb_evBoxOk 6 ⟨12185, 12441, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_248 :
    b6p1_03bb_evBoxOk 6 ⟨12441, 12697, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_249 :
    b6p1_03bb_evBoxOk 6 ⟨12697, 12953, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_250 :
    b6p1_03bb_evBoxOk 6 ⟨12953, 13209, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_251 :
    b6p1_03bb_evBoxOk 6 ⟨13209, 13465, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_252 :
    b6p1_03bb_evBoxOk 6 ⟨13465, 13721, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_253 :
    b6p1_03bb_evBoxOk 6 ⟨13721, 13977, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_254 :
    b6p1_03bb_evBoxOk 6 ⟨13977, 14233, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_255 :
    b6p1_03bb_evBoxOk 6 ⟨14233, 14489, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_256 :
    b6p1_03bb_evBoxOk 6 ⟨14489, 14745, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_257 :
    b6p1_03bb_evBoxOk 6 ⟨14745, 15001, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_258 :
    b6p1_03bb_evBoxOk 6 ⟨15001, 15257, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_259 :
    b6p1_03bb_evBoxOk 6 ⟨15257, 15513, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_260 :
    b6p1_03bb_evBoxOk 6 ⟨15513, 16025, 512, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_261 :
    b6p1_03bb_evBoxOk 6 ⟨16025, 16537, 512, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_262 :
    b6p1_03bb_evBoxOk 6 ⟨16537, 17049, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_263 :
    b6p1_03bb_evBoxOk 6 ⟨17049, 17561, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_264 :
    b6p1_03bb_evBoxOk 6 ⟨17561, 18073, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_265 :
    b6p1_03bb_evBoxOk 6 ⟨18073, 18585, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_266 :
    b6p1_03bb_evBoxOk 6 ⟨18585, 19097, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_267 :
    b6p1_03bb_evBoxOk 6 ⟨19097, 19609, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_268 :
    b6p1_03bb_evBoxOk 6 ⟨19609, 20121, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_269 :
    b6p1_03bb_evBoxOk 6 ⟨20121, 20633, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_270 :
    b6p1_03bb_evBoxOk 6 ⟨20633, 21145, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_271 :
    b6p1_03bb_evBoxOk 6 ⟨21145, 21657, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_272 :
    b6p1_03bb_evBoxOk 6 ⟨21657, 22169, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_273 :
    b6p1_03bb_evBoxOk 6 ⟨22169, 22681, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_274 :
    b6p1_03bb_evBoxOk 6 ⟨22681, 23193, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_275 :
    b6p1_03bb_evBoxOk 6 ⟨23193, 23705, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_276 :
    b6p1_03bb_evBoxOk 6 ⟨23705, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      b6p1_03bb_m11Col b6p1_03bb_m12Col b6p1_03bb_m22Col
      b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      6 48 1
      4385 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      b6p1_03bb_m11Col b6p1_03bb_m12Col b6p1_03bb_m22Col
      b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      6 48 1
      7 1 (b6p1_03bb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_59 <|
  hr
private theorem b6p1_03bb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      b6p1_03bb_m11Col b6p1_03bb_m12Col b6p1_03bb_m22Col
      b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      6 48 1
      5209 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      b6p1_03bb_m11Col b6p1_03bb_m12Col b6p1_03bb_m22Col
      b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      6 48 1
      4385 512 (b6p1_03bb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_119 <|
  hr
private theorem b6p1_03bb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      b6p1_03bb_m11Col b6p1_03bb_m12Col b6p1_03bb_m22Col
      b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      6 48 1
      6041 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      b6p1_03bb_m11Col b6p1_03bb_m12Col b6p1_03bb_m22Col
      b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      6 48 1
      5209 512 (b6p1_03bb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_179 <|
  hr
private theorem b6p1_03bb_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      b6p1_03bb_m11Col b6p1_03bb_m12Col b6p1_03bb_m22Col
      b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      6 48 1
      10521 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      b6p1_03bb_m11Col b6p1_03bb_m12Col b6p1_03bb_m22Col
      b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      6 48 1
      6041 512 (b6p1_03bb_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_239 <|
  hr
private theorem b6p1_03bb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      b6p1_03bb_m11Col b6p1_03bb_m12Col b6p1_03bb_m22Col
      b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      6 48 1
      10521 512 b6p1_03bb_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_ev6_276 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6p1_03bb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_m11 b6p1_03bb_m12 b6p1_03bb_m22
      b6p1_03bb_m11Col b6p1_03bb_m12Col b6p1_03bb_m22Col
      b6p1_03bb_hsI b6p1_03bb_hσI b6p1_03bb_heI
      6 48 1
      7 1 b6p1_03bb_ev6_boxes = true :=
  b6p1_03bb_ev6_ok_s0 <|
  b6p1_03bb_ev6_ok_s1 <|
  b6p1_03bb_ev6_ok_s2 <|
  b6p1_03bb_ev6_ok_s3 <|
  b6p1_03bb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
