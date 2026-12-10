/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner01abCore

/-!
# Mixed Even Chunk 3 for `[0.51425,0.515]x[1.3575,1.359375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7bbco_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_01ab_ev6_0 :
    m7bbco_01ab_evBoxOk 6 ⟨3584, 3585, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_1 :
    m7bbco_01ab_evBoxOk 6 ⟨3585, 3587, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_2 :
    m7bbco_01ab_evBoxOk 6 ⟨3587, 3591, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_3 :
    m7bbco_01ab_evBoxOk 6 ⟨3591, 3599, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_4 :
    m7bbco_01ab_evBoxOk 6 ⟨3599, 3607, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_5 :
    m7bbco_01ab_evBoxOk 6 ⟨3607, 3623, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_6 :
    m7bbco_01ab_evBoxOk 6 ⟨3623, 3639, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_7 :
    m7bbco_01ab_evBoxOk 6 ⟨3639, 3655, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_8 :
    m7bbco_01ab_evBoxOk 6 ⟨3655, 3671, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_9 :
    m7bbco_01ab_evBoxOk 6 ⟨3671, 3687, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_10 :
    m7bbco_01ab_evBoxOk 6 ⟨3687, 3703, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_11 :
    m7bbco_01ab_evBoxOk 6 ⟨3703, 3719, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_12 :
    m7bbco_01ab_evBoxOk 6 ⟨3719, 3735, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_13 :
    m7bbco_01ab_evBoxOk 6 ⟨3735, 3767, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_14 :
    m7bbco_01ab_evBoxOk 6 ⟨3767, 3799, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_15 :
    m7bbco_01ab_evBoxOk 6 ⟨3799, 3831, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_16 :
    m7bbco_01ab_evBoxOk 6 ⟨3831, 3863, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_17 :
    m7bbco_01ab_evBoxOk 6 ⟨3863, 3895, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_18 :
    m7bbco_01ab_evBoxOk 6 ⟨3895, 3927, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_19 :
    m7bbco_01ab_evBoxOk 6 ⟨3927, 3959, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_20 :
    m7bbco_01ab_evBoxOk 6 ⟨3959, 3991, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_21 :
    m7bbco_01ab_evBoxOk 6 ⟨3991, 4023, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_22 :
    m7bbco_01ab_evBoxOk 6 ⟨4023, 4055, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_23 :
    m7bbco_01ab_evBoxOk 6 ⟨4055, 4087, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_24 :
    m7bbco_01ab_evBoxOk 6 ⟨4087, 4119, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_25 :
    m7bbco_01ab_evBoxOk 6 ⟨4119, 4151, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_26 :
    m7bbco_01ab_evBoxOk 6 ⟨4151, 4183, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_27 :
    m7bbco_01ab_evBoxOk 6 ⟨4183, 4215, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_28 :
    m7bbco_01ab_evBoxOk 6 ⟨4215, 4247, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_29 :
    m7bbco_01ab_evBoxOk 6 ⟨4247, 4279, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_30 :
    m7bbco_01ab_evBoxOk 6 ⟨4279, 4311, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_31 :
    m7bbco_01ab_evBoxOk 6 ⟨4311, 4343, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_32 :
    m7bbco_01ab_evBoxOk 6 ⟨4343, 4375, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_33 :
    m7bbco_01ab_evBoxOk 6 ⟨4375, 4407, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_34 :
    m7bbco_01ab_evBoxOk 6 ⟨4407, 4439, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_35 :
    m7bbco_01ab_evBoxOk 6 ⟨4439, 4471, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_36 :
    m7bbco_01ab_evBoxOk 6 ⟨4471, 4503, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_37 :
    m7bbco_01ab_evBoxOk 6 ⟨4503, 4519, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_38 :
    m7bbco_01ab_evBoxOk 6 ⟨4519, 4535, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_39 :
    m7bbco_01ab_evBoxOk 6 ⟨4535, 4551, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_40 :
    m7bbco_01ab_evBoxOk 6 ⟨4551, 4567, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_41 :
    m7bbco_01ab_evBoxOk 6 ⟨4567, 4583, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_42 :
    m7bbco_01ab_evBoxOk 6 ⟨4583, 4599, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_43 :
    m7bbco_01ab_evBoxOk 6 ⟨4599, 4615, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_44 :
    m7bbco_01ab_evBoxOk 6 ⟨4615, 4631, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_45 :
    m7bbco_01ab_evBoxOk 6 ⟨4631, 4647, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_46 :
    m7bbco_01ab_evBoxOk 6 ⟨4647, 4663, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_47 :
    m7bbco_01ab_evBoxOk 6 ⟨4663, 4679, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_48 :
    m7bbco_01ab_evBoxOk 6 ⟨4679, 4695, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_49 :
    m7bbco_01ab_evBoxOk 6 ⟨4695, 4711, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_50 :
    m7bbco_01ab_evBoxOk 6 ⟨4711, 4727, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_51 :
    m7bbco_01ab_evBoxOk 6 ⟨4727, 4743, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_52 :
    m7bbco_01ab_evBoxOk 6 ⟨4743, 4759, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_53 :
    m7bbco_01ab_evBoxOk 6 ⟨4759, 4775, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_54 :
    m7bbco_01ab_evBoxOk 6 ⟨4775, 4791, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_55 :
    m7bbco_01ab_evBoxOk 6 ⟨4791, 4807, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_56 :
    m7bbco_01ab_evBoxOk 6 ⟨4807, 4823, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_57 :
    m7bbco_01ab_evBoxOk 6 ⟨4823, 4831, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_58 :
    m7bbco_01ab_evBoxOk 6 ⟨4831, 4839, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_59 :
    m7bbco_01ab_evBoxOk 6 ⟨4839, 4847, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_60 :
    m7bbco_01ab_evBoxOk 6 ⟨4847, 4855, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_61 :
    m7bbco_01ab_evBoxOk 6 ⟨4855, 4863, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_62 :
    m7bbco_01ab_evBoxOk 6 ⟨4863, 4871, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_63 :
    m7bbco_01ab_evBoxOk 6 ⟨4871, 4879, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_64 :
    m7bbco_01ab_evBoxOk 6 ⟨4879, 4887, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_65 :
    m7bbco_01ab_evBoxOk 6 ⟨4887, 4895, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_66 :
    m7bbco_01ab_evBoxOk 6 ⟨4895, 4903, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_67 :
    m7bbco_01ab_evBoxOk 6 ⟨4903, 4911, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_68 :
    m7bbco_01ab_evBoxOk 6 ⟨4911, 4919, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_69 :
    m7bbco_01ab_evBoxOk 6 ⟨4919, 4927, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_70 :
    m7bbco_01ab_evBoxOk 6 ⟨4927, 4935, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_71 :
    m7bbco_01ab_evBoxOk 6 ⟨4935, 4943, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_72 :
    m7bbco_01ab_evBoxOk 6 ⟨4943, 4951, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_73 :
    m7bbco_01ab_evBoxOk 6 ⟨4951, 4959, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_74 :
    m7bbco_01ab_evBoxOk 6 ⟨4959, 4967, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_75 :
    m7bbco_01ab_evBoxOk 6 ⟨4967, 4975, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_76 :
    m7bbco_01ab_evBoxOk 6 ⟨4975, 4983, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_77 :
    m7bbco_01ab_evBoxOk 6 ⟨4983, 4991, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_78 :
    m7bbco_01ab_evBoxOk 6 ⟨4991, 4999, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_79 :
    m7bbco_01ab_evBoxOk 6 ⟨4999, 5007, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_80 :
    m7bbco_01ab_evBoxOk 6 ⟨5007, 5015, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_81 :
    m7bbco_01ab_evBoxOk 6 ⟨5015, 5023, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_82 :
    m7bbco_01ab_evBoxOk 6 ⟨5023, 5031, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_83 :
    m7bbco_01ab_evBoxOk 6 ⟨5031, 5039, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_84 :
    m7bbco_01ab_evBoxOk 6 ⟨5039, 5047, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_85 :
    m7bbco_01ab_evBoxOk 6 ⟨5047, 5055, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_86 :
    m7bbco_01ab_evBoxOk 6 ⟨5055, 5063, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_87 :
    m7bbco_01ab_evBoxOk 6 ⟨5063, 5071, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_88 :
    m7bbco_01ab_evBoxOk 6 ⟨5071, 5079, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_89 :
    m7bbco_01ab_evBoxOk 6 ⟨5079, 5087, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_90 :
    m7bbco_01ab_evBoxOk 6 ⟨5087, 5095, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_91 :
    m7bbco_01ab_evBoxOk 6 ⟨5095, 5103, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_92 :
    m7bbco_01ab_evBoxOk 6 ⟨5103, 5111, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_93 :
    m7bbco_01ab_evBoxOk 6 ⟨5111, 5119, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_94 :
    m7bbco_01ab_evBoxOk 6 ⟨5119, 5127, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_95 :
    m7bbco_01ab_evBoxOk 6 ⟨5127, 5135, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_96 :
    m7bbco_01ab_evBoxOk 6 ⟨5135, 5151, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_97 :
    m7bbco_01ab_evBoxOk 6 ⟨5151, 5167, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_98 :
    m7bbco_01ab_evBoxOk 6 ⟨5167, 5183, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_99 :
    m7bbco_01ab_evBoxOk 6 ⟨5183, 5199, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_100 :
    m7bbco_01ab_evBoxOk 6 ⟨5199, 5215, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_101 :
    m7bbco_01ab_evBoxOk 6 ⟨5215, 5231, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_102 :
    m7bbco_01ab_evBoxOk 6 ⟨5231, 5247, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_103 :
    m7bbco_01ab_evBoxOk 6 ⟨5247, 5263, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_104 :
    m7bbco_01ab_evBoxOk 6 ⟨5263, 5279, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_105 :
    m7bbco_01ab_evBoxOk 6 ⟨5279, 5295, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_106 :
    m7bbco_01ab_evBoxOk 6 ⟨5295, 5311, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_107 :
    m7bbco_01ab_evBoxOk 6 ⟨5311, 5327, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_108 :
    m7bbco_01ab_evBoxOk 6 ⟨5327, 5343, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_109 :
    m7bbco_01ab_evBoxOk 6 ⟨5343, 5359, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_110 :
    m7bbco_01ab_evBoxOk 6 ⟨5359, 5375, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_111 :
    m7bbco_01ab_evBoxOk 6 ⟨5375, 5391, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_112 :
    m7bbco_01ab_evBoxOk 6 ⟨5391, 5407, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_113 :
    m7bbco_01ab_evBoxOk 6 ⟨5407, 5423, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_114 :
    m7bbco_01ab_evBoxOk 6 ⟨5423, 5439, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_115 :
    m7bbco_01ab_evBoxOk 6 ⟨5439, 5455, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_116 :
    m7bbco_01ab_evBoxOk 6 ⟨5455, 5471, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_117 :
    m7bbco_01ab_evBoxOk 6 ⟨5471, 5487, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_118 :
    m7bbco_01ab_evBoxOk 6 ⟨5487, 5503, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_119 :
    m7bbco_01ab_evBoxOk 6 ⟨5503, 5535, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_120 :
    m7bbco_01ab_evBoxOk 6 ⟨5535, 5567, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_121 :
    m7bbco_01ab_evBoxOk 6 ⟨5567, 5599, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_122 :
    m7bbco_01ab_evBoxOk 6 ⟨5599, 5631, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_123 :
    m7bbco_01ab_evBoxOk 6 ⟨5631, 5663, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_124 :
    m7bbco_01ab_evBoxOk 6 ⟨5663, 5695, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_125 :
    m7bbco_01ab_evBoxOk 6 ⟨5695, 5727, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_126 :
    m7bbco_01ab_evBoxOk 6 ⟨5727, 5759, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_127 :
    m7bbco_01ab_evBoxOk 6 ⟨5759, 5791, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_128 :
    m7bbco_01ab_evBoxOk 6 ⟨5791, 5823, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_129 :
    m7bbco_01ab_evBoxOk 6 ⟨5823, 5855, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_130 :
    m7bbco_01ab_evBoxOk 6 ⟨5855, 5887, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_131 :
    m7bbco_01ab_evBoxOk 6 ⟨5887, 5919, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_132 :
    m7bbco_01ab_evBoxOk 6 ⟨5919, 5951, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_133 :
    m7bbco_01ab_evBoxOk 6 ⟨5951, 5983, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_134 :
    m7bbco_01ab_evBoxOk 6 ⟨5983, 6015, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_135 :
    m7bbco_01ab_evBoxOk 6 ⟨6015, 6047, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_136 :
    m7bbco_01ab_evBoxOk 6 ⟨6047, 6079, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_137 :
    m7bbco_01ab_evBoxOk 6 ⟨6079, 6111, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_138 :
    m7bbco_01ab_evBoxOk 6 ⟨6111, 6143, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_139 :
    m7bbco_01ab_evBoxOk 6 ⟨6143, 6175, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_140 :
    m7bbco_01ab_evBoxOk 6 ⟨6175, 6207, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_141 :
    m7bbco_01ab_evBoxOk 6 ⟨6207, 6239, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_142 :
    m7bbco_01ab_evBoxOk 6 ⟨6239, 6271, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_143 :
    m7bbco_01ab_evBoxOk 6 ⟨6271, 6303, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_144 :
    m7bbco_01ab_evBoxOk 6 ⟨6303, 6335, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_145 :
    m7bbco_01ab_evBoxOk 6 ⟨6335, 6367, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_146 :
    m7bbco_01ab_evBoxOk 6 ⟨6367, 6399, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_147 :
    m7bbco_01ab_evBoxOk 6 ⟨6399, 6431, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_148 :
    m7bbco_01ab_evBoxOk 6 ⟨6431, 6463, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_149 :
    m7bbco_01ab_evBoxOk 6 ⟨6463, 6495, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_150 :
    m7bbco_01ab_evBoxOk 6 ⟨6495, 6559, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_151 :
    m7bbco_01ab_evBoxOk 6 ⟨6559, 6623, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_152 :
    m7bbco_01ab_evBoxOk 6 ⟨6623, 6687, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_153 :
    m7bbco_01ab_evBoxOk 6 ⟨6687, 6751, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_154 :
    m7bbco_01ab_evBoxOk 6 ⟨6751, 6815, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_155 :
    m7bbco_01ab_evBoxOk 6 ⟨6815, 6879, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_156 :
    m7bbco_01ab_evBoxOk 6 ⟨6879, 6943, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_157 :
    m7bbco_01ab_evBoxOk 6 ⟨6943, 7007, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_158 :
    m7bbco_01ab_evBoxOk 6 ⟨7007, 7071, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_159 :
    m7bbco_01ab_evBoxOk 6 ⟨7071, 7135, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_160 :
    m7bbco_01ab_evBoxOk 6 ⟨7135, 7199, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_161 :
    m7bbco_01ab_evBoxOk 6 ⟨7199, 7263, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_162 :
    m7bbco_01ab_evBoxOk 6 ⟨7263, 7327, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_163 :
    m7bbco_01ab_evBoxOk 6 ⟨7327, 7391, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_164 :
    m7bbco_01ab_evBoxOk 6 ⟨7391, 7455, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_165 :
    m7bbco_01ab_evBoxOk 6 ⟨7455, 7519, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_166 :
    m7bbco_01ab_evBoxOk 6 ⟨7519, 7583, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_167 :
    m7bbco_01ab_evBoxOk 6 ⟨7583, 7647, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_168 :
    m7bbco_01ab_evBoxOk 6 ⟨7647, 7711, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_169 :
    m7bbco_01ab_evBoxOk 6 ⟨7711, 7775, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_170 :
    m7bbco_01ab_evBoxOk 6 ⟨7775, 7839, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_171 :
    m7bbco_01ab_evBoxOk 6 ⟨7839, 7967, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_172 :
    m7bbco_01ab_evBoxOk 6 ⟨7967, 8095, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_173 :
    m7bbco_01ab_evBoxOk 6 ⟨8095, 8223, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_174 :
    m7bbco_01ab_evBoxOk 6 ⟨8223, 8351, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_175 :
    m7bbco_01ab_evBoxOk 6 ⟨8351, 8479, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_176 :
    m7bbco_01ab_evBoxOk 6 ⟨8479, 8607, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_177 :
    m7bbco_01ab_evBoxOk 6 ⟨8607, 8735, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_178 :
    m7bbco_01ab_evBoxOk 6 ⟨8735, 8863, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_179 :
    m7bbco_01ab_evBoxOk 6 ⟨8863, 8991, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_180 :
    m7bbco_01ab_evBoxOk 6 ⟨8991, 9119, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_181 :
    m7bbco_01ab_evBoxOk 6 ⟨9119, 9247, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_182 :
    m7bbco_01ab_evBoxOk 6 ⟨9247, 9375, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_183 :
    m7bbco_01ab_evBoxOk 6 ⟨9375, 9503, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_184 :
    m7bbco_01ab_evBoxOk 6 ⟨9503, 9631, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_185 :
    m7bbco_01ab_evBoxOk 6 ⟨9631, 9759, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_186 :
    m7bbco_01ab_evBoxOk 6 ⟨9759, 9887, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_187 :
    m7bbco_01ab_evBoxOk 6 ⟨9887, 10015, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_188 :
    m7bbco_01ab_evBoxOk 6 ⟨10015, 10271, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_189 :
    m7bbco_01ab_evBoxOk 6 ⟨10271, 10527, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_190 :
    m7bbco_01ab_evBoxOk 6 ⟨10527, 10783, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_191 :
    m7bbco_01ab_evBoxOk 6 ⟨10783, 11039, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_192 :
    m7bbco_01ab_evBoxOk 6 ⟨11039, 11295, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_193 :
    m7bbco_01ab_evBoxOk 6 ⟨11295, 11551, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_194 :
    m7bbco_01ab_evBoxOk 6 ⟨11551, 11807, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_195 :
    m7bbco_01ab_evBoxOk 6 ⟨11807, 12063, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_196 :
    m7bbco_01ab_evBoxOk 6 ⟨12063, 12319, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_197 :
    m7bbco_01ab_evBoxOk 6 ⟨12319, 12575, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_198 :
    m7bbco_01ab_evBoxOk 6 ⟨12575, 12831, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_199 :
    m7bbco_01ab_evBoxOk 6 ⟨12831, 13087, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_200 :
    m7bbco_01ab_evBoxOk 6 ⟨13087, 13343, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_201 :
    m7bbco_01ab_evBoxOk 6 ⟨13343, 13599, 512, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_202 :
    m7bbco_01ab_evBoxOk 6 ⟨13599, 13855, 512, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_203 :
    m7bbco_01ab_evBoxOk 6 ⟨13855, 14111, 512, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_204 :
    m7bbco_01ab_evBoxOk 6 ⟨14111, 14367, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_205 :
    m7bbco_01ab_evBoxOk 6 ⟨14367, 14879, 512, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_206 :
    m7bbco_01ab_evBoxOk 6 ⟨14879, 15391, 512, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_207 :
    m7bbco_01ab_evBoxOk 6 ⟨15391, 15903, 512, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_208 :
    m7bbco_01ab_evBoxOk 6 ⟨15903, 16415, 512, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_209 :
    m7bbco_01ab_evBoxOk 6 ⟨16415, 16927, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_210 :
    m7bbco_01ab_evBoxOk 6 ⟨16927, 17439, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_211 :
    m7bbco_01ab_evBoxOk 6 ⟨17439, 17951, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_212 :
    m7bbco_01ab_evBoxOk 6 ⟨17951, 18463, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_213 :
    m7bbco_01ab_evBoxOk 6 ⟨18463, 18975, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_214 :
    m7bbco_01ab_evBoxOk 6 ⟨18975, 19487, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_215 :
    m7bbco_01ab_evBoxOk 6 ⟨19487, 19999, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_216 :
    m7bbco_01ab_evBoxOk 6 ⟨19999, 20511, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_217 :
    m7bbco_01ab_evBoxOk 6 ⟨20511, 21023, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_218 :
    m7bbco_01ab_evBoxOk 6 ⟨21023, 21535, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_219 :
    m7bbco_01ab_evBoxOk 6 ⟨21535, 22047, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_220 :
    m7bbco_01ab_evBoxOk 6 ⟨22047, 22559, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_221 :
    m7bbco_01ab_evBoxOk 6 ⟨22559, 23071, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_222 :
    m7bbco_01ab_evBoxOk 6 ⟨23071, 24095, 512, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_223 :
    m7bbco_01ab_evBoxOk 6 ⟨24095, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_m11 m7bbco_01ab_m12 m7bbco_01ab_m22
      m7bbco_01ab_m11Col m7bbco_01ab_m12Col m7bbco_01ab_m22Col
      m7bbco_01ab_hsI m7bbco_01ab_hσI m7bbco_01ab_heI
      6 48 1
      4847 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_m11 m7bbco_01ab_m12 m7bbco_01ab_m22
      m7bbco_01ab_m11Col m7bbco_01ab_m12Col m7bbco_01ab_m22Col
      m7bbco_01ab_hsI m7bbco_01ab_hσI m7bbco_01ab_heI
      6 48 1
      7 1 (m7bbco_01ab_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_59 <|
  hr
private theorem m7bbco_01ab_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_m11 m7bbco_01ab_m12 m7bbco_01ab_m22
      m7bbco_01ab_m11Col m7bbco_01ab_m12Col m7bbco_01ab_m22Col
      m7bbco_01ab_hsI m7bbco_01ab_hσI m7bbco_01ab_heI
      6 48 1
      5535 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_m11 m7bbco_01ab_m12 m7bbco_01ab_m22
      m7bbco_01ab_m11Col m7bbco_01ab_m12Col m7bbco_01ab_m22Col
      m7bbco_01ab_hsI m7bbco_01ab_hσI m7bbco_01ab_heI
      6 48 1
      4847 512 (m7bbco_01ab_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_119 <|
  hr
private theorem m7bbco_01ab_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_m11 m7bbco_01ab_m12 m7bbco_01ab_m22
      m7bbco_01ab_m11Col m7bbco_01ab_m12Col m7bbco_01ab_m22Col
      m7bbco_01ab_hsI m7bbco_01ab_hσI m7bbco_01ab_heI
      6 48 1
      8991 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_m11 m7bbco_01ab_m12 m7bbco_01ab_m22
      m7bbco_01ab_m11Col m7bbco_01ab_m12Col m7bbco_01ab_m22Col
      m7bbco_01ab_hsI m7bbco_01ab_hσI m7bbco_01ab_heI
      6 48 1
      5535 512 (m7bbco_01ab_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_179 <|
  hr
private theorem m7bbco_01ab_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_m11 m7bbco_01ab_m12 m7bbco_01ab_m22
      m7bbco_01ab_m11Col m7bbco_01ab_m12Col m7bbco_01ab_m22Col
      m7bbco_01ab_hsI m7bbco_01ab_hσI m7bbco_01ab_heI
      6 48 1
      8991 512 m7bbco_01ab_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_ev6_223 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bbco_01ab_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_m11 m7bbco_01ab_m12 m7bbco_01ab_m22
      m7bbco_01ab_m11Col m7bbco_01ab_m12Col m7bbco_01ab_m22Col
      m7bbco_01ab_hsI m7bbco_01ab_hσI m7bbco_01ab_heI
      6 48 1
      7 1 m7bbco_01ab_ev6_boxes = true :=
  m7bbco_01ab_ev6_ok_s0 <|
  m7bbco_01ab_ev6_ok_s1 <|
  m7bbco_01ab_ev6_ok_s2 <|
  m7bbco_01ab_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
