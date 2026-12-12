/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR104aCore

/-!
# Mixed Even Chunk 3 for `[0.51425,0.515]x[1.3665,1.36725]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7hr1_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_04a_ev6_0 :
    m7hr1_04a_evBoxOk 6 ⟨3584, 3585, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_1 :
    m7hr1_04a_evBoxOk 6 ⟨3585, 3587, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_2 :
    m7hr1_04a_evBoxOk 6 ⟨3587, 3591, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_3 :
    m7hr1_04a_evBoxOk 6 ⟨3591, 3599, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_4 :
    m7hr1_04a_evBoxOk 6 ⟨3599, 3607, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_5 :
    m7hr1_04a_evBoxOk 6 ⟨3607, 3623, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_6 :
    m7hr1_04a_evBoxOk 6 ⟨3623, 3639, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_7 :
    m7hr1_04a_evBoxOk 6 ⟨3639, 3655, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_8 :
    m7hr1_04a_evBoxOk 6 ⟨3655, 3671, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_9 :
    m7hr1_04a_evBoxOk 6 ⟨3671, 3687, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_10 :
    m7hr1_04a_evBoxOk 6 ⟨3687, 3703, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_11 :
    m7hr1_04a_evBoxOk 6 ⟨3703, 3719, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_12 :
    m7hr1_04a_evBoxOk 6 ⟨3719, 3735, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_13 :
    m7hr1_04a_evBoxOk 6 ⟨3735, 3751, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_14 :
    m7hr1_04a_evBoxOk 6 ⟨3751, 3783, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_15 :
    m7hr1_04a_evBoxOk 6 ⟨3783, 3815, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_16 :
    m7hr1_04a_evBoxOk 6 ⟨3815, 3847, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_17 :
    m7hr1_04a_evBoxOk 6 ⟨3847, 3879, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_18 :
    m7hr1_04a_evBoxOk 6 ⟨3879, 3911, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_19 :
    m7hr1_04a_evBoxOk 6 ⟨3911, 3927, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_20 :
    m7hr1_04a_evBoxOk 6 ⟨3927, 3943, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_21 :
    m7hr1_04a_evBoxOk 6 ⟨3943, 3959, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_22 :
    m7hr1_04a_evBoxOk 6 ⟨3959, 3975, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_23 :
    m7hr1_04a_evBoxOk 6 ⟨3975, 3991, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_24 :
    m7hr1_04a_evBoxOk 6 ⟨3991, 4007, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_25 :
    m7hr1_04a_evBoxOk 6 ⟨4007, 4023, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_26 :
    m7hr1_04a_evBoxOk 6 ⟨4023, 4039, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_27 :
    m7hr1_04a_evBoxOk 6 ⟨4039, 4055, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_28 :
    m7hr1_04a_evBoxOk 6 ⟨4055, 4071, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_29 :
    m7hr1_04a_evBoxOk 6 ⟨4071, 4087, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_30 :
    m7hr1_04a_evBoxOk 6 ⟨4087, 4103, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_31 :
    m7hr1_04a_evBoxOk 6 ⟨4103, 4119, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_32 :
    m7hr1_04a_evBoxOk 6 ⟨4119, 4135, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_33 :
    m7hr1_04a_evBoxOk 6 ⟨4135, 4151, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_34 :
    m7hr1_04a_evBoxOk 6 ⟨4151, 4167, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_35 :
    m7hr1_04a_evBoxOk 6 ⟨4167, 4183, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_36 :
    m7hr1_04a_evBoxOk 6 ⟨4183, 4199, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_37 :
    m7hr1_04a_evBoxOk 6 ⟨4199, 4231, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_38 :
    m7hr1_04a_evBoxOk 6 ⟨4231, 4263, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_39 :
    m7hr1_04a_evBoxOk 6 ⟨4263, 4295, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_40 :
    m7hr1_04a_evBoxOk 6 ⟨4295, 4327, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_41 :
    m7hr1_04a_evBoxOk 6 ⟨4327, 4359, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_42 :
    m7hr1_04a_evBoxOk 6 ⟨4359, 4391, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_43 :
    m7hr1_04a_evBoxOk 6 ⟨4391, 4423, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_44 :
    m7hr1_04a_evBoxOk 6 ⟨4423, 4439, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_45 :
    m7hr1_04a_evBoxOk 6 ⟨4439, 4455, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_46 :
    m7hr1_04a_evBoxOk 6 ⟨4455, 4471, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_47 :
    m7hr1_04a_evBoxOk 6 ⟨4471, 4487, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_48 :
    m7hr1_04a_evBoxOk 6 ⟨4487, 4503, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_49 :
    m7hr1_04a_evBoxOk 6 ⟨4503, 4519, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_50 :
    m7hr1_04a_evBoxOk 6 ⟨4519, 4535, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_51 :
    m7hr1_04a_evBoxOk 6 ⟨4535, 4551, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_52 :
    m7hr1_04a_evBoxOk 6 ⟨4551, 4567, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_53 :
    m7hr1_04a_evBoxOk 6 ⟨4567, 4583, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_54 :
    m7hr1_04a_evBoxOk 6 ⟨4583, 4599, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_55 :
    m7hr1_04a_evBoxOk 6 ⟨4599, 4615, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_56 :
    m7hr1_04a_evBoxOk 6 ⟨4615, 4631, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_57 :
    m7hr1_04a_evBoxOk 6 ⟨4631, 4647, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_58 :
    m7hr1_04a_evBoxOk 6 ⟨4647, 4663, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_59 :
    m7hr1_04a_evBoxOk 6 ⟨4663, 4679, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_60 :
    m7hr1_04a_evBoxOk 6 ⟨4679, 4695, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_61 :
    m7hr1_04a_evBoxOk 6 ⟨4695, 4711, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_62 :
    m7hr1_04a_evBoxOk 6 ⟨4711, 4727, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_63 :
    m7hr1_04a_evBoxOk 6 ⟨4727, 4743, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_64 :
    m7hr1_04a_evBoxOk 6 ⟨4743, 4759, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_65 :
    m7hr1_04a_evBoxOk 6 ⟨4759, 4775, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_66 :
    m7hr1_04a_evBoxOk 6 ⟨4775, 4791, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_67 :
    m7hr1_04a_evBoxOk 6 ⟨4791, 4807, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_68 :
    m7hr1_04a_evBoxOk 6 ⟨4807, 4823, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_69 :
    m7hr1_04a_evBoxOk 6 ⟨4823, 4831, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_70 :
    m7hr1_04a_evBoxOk 6 ⟨4831, 4839, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_71 :
    m7hr1_04a_evBoxOk 6 ⟨4839, 4847, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_72 :
    m7hr1_04a_evBoxOk 6 ⟨4847, 4855, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_73 :
    m7hr1_04a_evBoxOk 6 ⟨4855, 4863, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_74 :
    m7hr1_04a_evBoxOk 6 ⟨4863, 4871, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_75 :
    m7hr1_04a_evBoxOk 6 ⟨4871, 4879, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_76 :
    m7hr1_04a_evBoxOk 6 ⟨4879, 4887, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_77 :
    m7hr1_04a_evBoxOk 6 ⟨4887, 4895, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_78 :
    m7hr1_04a_evBoxOk 6 ⟨4895, 4903, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_79 :
    m7hr1_04a_evBoxOk 6 ⟨4903, 4911, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_80 :
    m7hr1_04a_evBoxOk 6 ⟨4911, 4919, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_81 :
    m7hr1_04a_evBoxOk 6 ⟨4919, 4927, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_82 :
    m7hr1_04a_evBoxOk 6 ⟨4927, 4935, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_83 :
    m7hr1_04a_evBoxOk 6 ⟨4935, 4943, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_84 :
    m7hr1_04a_evBoxOk 6 ⟨4943, 4951, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_85 :
    m7hr1_04a_evBoxOk 6 ⟨4951, 4959, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_86 :
    m7hr1_04a_evBoxOk 6 ⟨4959, 4967, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_87 :
    m7hr1_04a_evBoxOk 6 ⟨4967, 4975, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_88 :
    m7hr1_04a_evBoxOk 6 ⟨4975, 4983, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_89 :
    m7hr1_04a_evBoxOk 6 ⟨4983, 4991, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_90 :
    m7hr1_04a_evBoxOk 6 ⟨4991, 4999, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_91 :
    m7hr1_04a_evBoxOk 6 ⟨4999, 5007, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_92 :
    m7hr1_04a_evBoxOk 6 ⟨5007, 5015, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_93 :
    m7hr1_04a_evBoxOk 6 ⟨5015, 5023, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_94 :
    m7hr1_04a_evBoxOk 6 ⟨5023, 5031, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_95 :
    m7hr1_04a_evBoxOk 6 ⟨5031, 5039, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_96 :
    m7hr1_04a_evBoxOk 6 ⟨5039, 5047, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_97 :
    m7hr1_04a_evBoxOk 6 ⟨5047, 5055, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_98 :
    m7hr1_04a_evBoxOk 6 ⟨5055, 5063, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_99 :
    m7hr1_04a_evBoxOk 6 ⟨5063, 5071, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_100 :
    m7hr1_04a_evBoxOk 6 ⟨5071, 5079, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_101 :
    m7hr1_04a_evBoxOk 6 ⟨5079, 5087, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_102 :
    m7hr1_04a_evBoxOk 6 ⟨5087, 5095, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_103 :
    m7hr1_04a_evBoxOk 6 ⟨5095, 5103, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_104 :
    m7hr1_04a_evBoxOk 6 ⟨5103, 5111, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_105 :
    m7hr1_04a_evBoxOk 6 ⟨5111, 5119, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_106 :
    m7hr1_04a_evBoxOk 6 ⟨5119, 5127, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_107 :
    m7hr1_04a_evBoxOk 6 ⟨5127, 5135, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_108 :
    m7hr1_04a_evBoxOk 6 ⟨5135, 5143, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_109 :
    m7hr1_04a_evBoxOk 6 ⟨5143, 5159, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_110 :
    m7hr1_04a_evBoxOk 6 ⟨5159, 5175, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_111 :
    m7hr1_04a_evBoxOk 6 ⟨5175, 5191, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_112 :
    m7hr1_04a_evBoxOk 6 ⟨5191, 5207, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_113 :
    m7hr1_04a_evBoxOk 6 ⟨5207, 5223, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_114 :
    m7hr1_04a_evBoxOk 6 ⟨5223, 5239, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_115 :
    m7hr1_04a_evBoxOk 6 ⟨5239, 5255, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_116 :
    m7hr1_04a_evBoxOk 6 ⟨5255, 5271, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_117 :
    m7hr1_04a_evBoxOk 6 ⟨5271, 5287, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_118 :
    m7hr1_04a_evBoxOk 6 ⟨5287, 5303, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_119 :
    m7hr1_04a_evBoxOk 6 ⟨5303, 5319, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_120 :
    m7hr1_04a_evBoxOk 6 ⟨5319, 5335, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_121 :
    m7hr1_04a_evBoxOk 6 ⟨5335, 5351, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_122 :
    m7hr1_04a_evBoxOk 6 ⟨5351, 5367, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_123 :
    m7hr1_04a_evBoxOk 6 ⟨5367, 5383, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_124 :
    m7hr1_04a_evBoxOk 6 ⟨5383, 5399, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_125 :
    m7hr1_04a_evBoxOk 6 ⟨5399, 5415, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_126 :
    m7hr1_04a_evBoxOk 6 ⟨5415, 5431, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_127 :
    m7hr1_04a_evBoxOk 6 ⟨5431, 5447, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_128 :
    m7hr1_04a_evBoxOk 6 ⟨5447, 5463, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_129 :
    m7hr1_04a_evBoxOk 6 ⟨5463, 5479, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_130 :
    m7hr1_04a_evBoxOk 6 ⟨5479, 5495, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_131 :
    m7hr1_04a_evBoxOk 6 ⟨5495, 5511, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_132 :
    m7hr1_04a_evBoxOk 6 ⟨5511, 5527, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_133 :
    m7hr1_04a_evBoxOk 6 ⟨5527, 5559, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_134 :
    m7hr1_04a_evBoxOk 6 ⟨5559, 5591, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_135 :
    m7hr1_04a_evBoxOk 6 ⟨5591, 5623, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_136 :
    m7hr1_04a_evBoxOk 6 ⟨5623, 5655, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_137 :
    m7hr1_04a_evBoxOk 6 ⟨5655, 5687, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_138 :
    m7hr1_04a_evBoxOk 6 ⟨5687, 5719, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_139 :
    m7hr1_04a_evBoxOk 6 ⟨5719, 5751, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_140 :
    m7hr1_04a_evBoxOk 6 ⟨5751, 5783, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_141 :
    m7hr1_04a_evBoxOk 6 ⟨5783, 5815, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_142 :
    m7hr1_04a_evBoxOk 6 ⟨5815, 5847, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_143 :
    m7hr1_04a_evBoxOk 6 ⟨5847, 5879, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_144 :
    m7hr1_04a_evBoxOk 6 ⟨5879, 5911, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_145 :
    m7hr1_04a_evBoxOk 6 ⟨5911, 5943, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_146 :
    m7hr1_04a_evBoxOk 6 ⟨5943, 5975, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_147 :
    m7hr1_04a_evBoxOk 6 ⟨5975, 6007, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_148 :
    m7hr1_04a_evBoxOk 6 ⟨6007, 6039, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_149 :
    m7hr1_04a_evBoxOk 6 ⟨6039, 6071, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_150 :
    m7hr1_04a_evBoxOk 6 ⟨6071, 6103, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_151 :
    m7hr1_04a_evBoxOk 6 ⟨6103, 6135, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_152 :
    m7hr1_04a_evBoxOk 6 ⟨6135, 6167, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_153 :
    m7hr1_04a_evBoxOk 6 ⟨6167, 6199, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_154 :
    m7hr1_04a_evBoxOk 6 ⟨6199, 6231, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_155 :
    m7hr1_04a_evBoxOk 6 ⟨6231, 6263, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_156 :
    m7hr1_04a_evBoxOk 6 ⟨6263, 6295, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_157 :
    m7hr1_04a_evBoxOk 6 ⟨6295, 6327, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_158 :
    m7hr1_04a_evBoxOk 6 ⟨6327, 6359, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_159 :
    m7hr1_04a_evBoxOk 6 ⟨6359, 6391, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_160 :
    m7hr1_04a_evBoxOk 6 ⟨6391, 6423, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_161 :
    m7hr1_04a_evBoxOk 6 ⟨6423, 6455, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_162 :
    m7hr1_04a_evBoxOk 6 ⟨6455, 6487, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_163 :
    m7hr1_04a_evBoxOk 6 ⟨6487, 6519, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_164 :
    m7hr1_04a_evBoxOk 6 ⟨6519, 6583, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_165 :
    m7hr1_04a_evBoxOk 6 ⟨6583, 6647, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_166 :
    m7hr1_04a_evBoxOk 6 ⟨6647, 6711, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_167 :
    m7hr1_04a_evBoxOk 6 ⟨6711, 6775, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_168 :
    m7hr1_04a_evBoxOk 6 ⟨6775, 6839, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_169 :
    m7hr1_04a_evBoxOk 6 ⟨6839, 6903, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_170 :
    m7hr1_04a_evBoxOk 6 ⟨6903, 6967, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_171 :
    m7hr1_04a_evBoxOk 6 ⟨6967, 7031, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_172 :
    m7hr1_04a_evBoxOk 6 ⟨7031, 7095, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_173 :
    m7hr1_04a_evBoxOk 6 ⟨7095, 7159, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_174 :
    m7hr1_04a_evBoxOk 6 ⟨7159, 7223, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_175 :
    m7hr1_04a_evBoxOk 6 ⟨7223, 7287, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_176 :
    m7hr1_04a_evBoxOk 6 ⟨7287, 7351, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_177 :
    m7hr1_04a_evBoxOk 6 ⟨7351, 7415, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_178 :
    m7hr1_04a_evBoxOk 6 ⟨7415, 7479, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_179 :
    m7hr1_04a_evBoxOk 6 ⟨7479, 7543, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_180 :
    m7hr1_04a_evBoxOk 6 ⟨7543, 7607, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_181 :
    m7hr1_04a_evBoxOk 6 ⟨7607, 7671, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_182 :
    m7hr1_04a_evBoxOk 6 ⟨7671, 7735, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_183 :
    m7hr1_04a_evBoxOk 6 ⟨7735, 7799, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_184 :
    m7hr1_04a_evBoxOk 6 ⟨7799, 7863, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_185 :
    m7hr1_04a_evBoxOk 6 ⟨7863, 7991, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_186 :
    m7hr1_04a_evBoxOk 6 ⟨7991, 8119, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_187 :
    m7hr1_04a_evBoxOk 6 ⟨8119, 8247, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_188 :
    m7hr1_04a_evBoxOk 6 ⟨8247, 8375, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_189 :
    m7hr1_04a_evBoxOk 6 ⟨8375, 8503, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_190 :
    m7hr1_04a_evBoxOk 6 ⟨8503, 8631, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_191 :
    m7hr1_04a_evBoxOk 6 ⟨8631, 8759, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_192 :
    m7hr1_04a_evBoxOk 6 ⟨8759, 8887, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_193 :
    m7hr1_04a_evBoxOk 6 ⟨8887, 9015, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_194 :
    m7hr1_04a_evBoxOk 6 ⟨9015, 9143, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_195 :
    m7hr1_04a_evBoxOk 6 ⟨9143, 9271, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_196 :
    m7hr1_04a_evBoxOk 6 ⟨9271, 9399, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_197 :
    m7hr1_04a_evBoxOk 6 ⟨9399, 9527, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_198 :
    m7hr1_04a_evBoxOk 6 ⟨9527, 9655, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_199 :
    m7hr1_04a_evBoxOk 6 ⟨9655, 9783, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_200 :
    m7hr1_04a_evBoxOk 6 ⟨9783, 9911, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_201 :
    m7hr1_04a_evBoxOk 6 ⟨9911, 10039, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_202 :
    m7hr1_04a_evBoxOk 6 ⟨10039, 10295, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_203 :
    m7hr1_04a_evBoxOk 6 ⟨10295, 10551, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_204 :
    m7hr1_04a_evBoxOk 6 ⟨10551, 10807, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_205 :
    m7hr1_04a_evBoxOk 6 ⟨10807, 11063, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_206 :
    m7hr1_04a_evBoxOk 6 ⟨11063, 11319, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_207 :
    m7hr1_04a_evBoxOk 6 ⟨11319, 11575, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_208 :
    m7hr1_04a_evBoxOk 6 ⟨11575, 11831, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_209 :
    m7hr1_04a_evBoxOk 6 ⟨11831, 12087, 512, 13, 5, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_210 :
    m7hr1_04a_evBoxOk 6 ⟨12087, 12343, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_211 :
    m7hr1_04a_evBoxOk 6 ⟨12343, 12599, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_212 :
    m7hr1_04a_evBoxOk 6 ⟨12599, 12855, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_213 :
    m7hr1_04a_evBoxOk 6 ⟨12855, 13111, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_214 :
    m7hr1_04a_evBoxOk 6 ⟨13111, 13367, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_215 :
    m7hr1_04a_evBoxOk 6 ⟨13367, 13623, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_216 :
    m7hr1_04a_evBoxOk 6 ⟨13623, 13879, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_217 :
    m7hr1_04a_evBoxOk 6 ⟨13879, 14135, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_218 :
    m7hr1_04a_evBoxOk 6 ⟨14135, 14391, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_219 :
    m7hr1_04a_evBoxOk 6 ⟨14391, 14903, 512, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_220 :
    m7hr1_04a_evBoxOk 6 ⟨14903, 15415, 512, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_221 :
    m7hr1_04a_evBoxOk 6 ⟨15415, 15927, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_222 :
    m7hr1_04a_evBoxOk 6 ⟨15927, 16439, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_223 :
    m7hr1_04a_evBoxOk 6 ⟨16439, 16951, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_224 :
    m7hr1_04a_evBoxOk 6 ⟨16951, 17463, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_225 :
    m7hr1_04a_evBoxOk 6 ⟨17463, 17975, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_226 :
    m7hr1_04a_evBoxOk 6 ⟨17975, 18487, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_227 :
    m7hr1_04a_evBoxOk 6 ⟨18487, 18999, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_228 :
    m7hr1_04a_evBoxOk 6 ⟨18999, 19511, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_229 :
    m7hr1_04a_evBoxOk 6 ⟨19511, 20023, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_230 :
    m7hr1_04a_evBoxOk 6 ⟨20023, 20535, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_231 :
    m7hr1_04a_evBoxOk 6 ⟨20535, 21047, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_232 :
    m7hr1_04a_evBoxOk 6 ⟨21047, 21559, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_233 :
    m7hr1_04a_evBoxOk 6 ⟨21559, 22071, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_234 :
    m7hr1_04a_evBoxOk 6 ⟨22071, 22583, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_235 :
    m7hr1_04a_evBoxOk 6 ⟨22583, 23095, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_236 :
    m7hr1_04a_evBoxOk 6 ⟨23095, 23607, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_237 :
    m7hr1_04a_evBoxOk 6 ⟨23607, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7hr1_04a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_m11 m7hr1_04a_m12 m7hr1_04a_m22
      m7hr1_04a_m11Col m7hr1_04a_m12Col m7hr1_04a_m22Col
      m7hr1_04a_hsI m7hr1_04a_hσI m7hr1_04a_heI
      6 48 1
      4679 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_m11 m7hr1_04a_m12 m7hr1_04a_m22
      m7hr1_04a_m11Col m7hr1_04a_m12Col m7hr1_04a_m22Col
      m7hr1_04a_hsI m7hr1_04a_hσI m7hr1_04a_heI
      6 48 1
      7 1 (m7hr1_04a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_59 <|
  hr
private theorem m7hr1_04a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_m11 m7hr1_04a_m12 m7hr1_04a_m22
      m7hr1_04a_m11Col m7hr1_04a_m12Col m7hr1_04a_m22Col
      m7hr1_04a_hsI m7hr1_04a_hσI m7hr1_04a_heI
      6 48 1
      5319 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_m11 m7hr1_04a_m12 m7hr1_04a_m22
      m7hr1_04a_m11Col m7hr1_04a_m12Col m7hr1_04a_m22Col
      m7hr1_04a_hsI m7hr1_04a_hσI m7hr1_04a_heI
      6 48 1
      4679 512 (m7hr1_04a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_119 <|
  hr
private theorem m7hr1_04a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_m11 m7hr1_04a_m12 m7hr1_04a_m22
      m7hr1_04a_m11Col m7hr1_04a_m12Col m7hr1_04a_m22Col
      m7hr1_04a_hsI m7hr1_04a_hσI m7hr1_04a_heI
      6 48 1
      7543 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_m11 m7hr1_04a_m12 m7hr1_04a_m22
      m7hr1_04a_m11Col m7hr1_04a_m12Col m7hr1_04a_m22Col
      m7hr1_04a_hsI m7hr1_04a_hσI m7hr1_04a_heI
      6 48 1
      5319 512 (m7hr1_04a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_179 <|
  hr
private theorem m7hr1_04a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_m11 m7hr1_04a_m12 m7hr1_04a_m22
      m7hr1_04a_m11Col m7hr1_04a_m12Col m7hr1_04a_m22Col
      m7hr1_04a_hsI m7hr1_04a_hσI m7hr1_04a_heI
      6 48 1
      7543 512 m7hr1_04a_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7hr1_04a_ev6_237 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7hr1_04a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_04a_m11 m7hr1_04a_m12 m7hr1_04a_m22
      m7hr1_04a_m11Col m7hr1_04a_m12Col m7hr1_04a_m22Col
      m7hr1_04a_hsI m7hr1_04a_hσI m7hr1_04a_heI
      6 48 1
      7 1 m7hr1_04a_ev6_boxes = true :=
  m7hr1_04a_ev6_ok_s0 <|
  m7hr1_04a_ev6_ok_s1 <|
  m7hr1_04a_ev6_ok_s2 <|
  m7hr1_04a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
