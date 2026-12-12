/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204bbabbCore

/-!
# Mixed Even Chunk 3 for `[0.516875,0.517]x[1.406125,1.40625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t12_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_04bbabb_ev6_0 :
    m9t12_04bbabb_evBoxOk 6 ⟨3584, 3585, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_1 :
    m9t12_04bbabb_evBoxOk 6 ⟨3585, 3587, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_2 :
    m9t12_04bbabb_evBoxOk 6 ⟨3587, 3591, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_3 :
    m9t12_04bbabb_evBoxOk 6 ⟨3591, 3599, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_4 :
    m9t12_04bbabb_evBoxOk 6 ⟨3599, 3607, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_5 :
    m9t12_04bbabb_evBoxOk 6 ⟨3607, 3623, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_6 :
    m9t12_04bbabb_evBoxOk 6 ⟨3623, 3639, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_7 :
    m9t12_04bbabb_evBoxOk 6 ⟨3639, 3655, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_8 :
    m9t12_04bbabb_evBoxOk 6 ⟨3655, 3671, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_9 :
    m9t12_04bbabb_evBoxOk 6 ⟨3671, 3687, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_10 :
    m9t12_04bbabb_evBoxOk 6 ⟨3687, 3703, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_11 :
    m9t12_04bbabb_evBoxOk 6 ⟨3703, 3719, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_12 :
    m9t12_04bbabb_evBoxOk 6 ⟨3719, 3735, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_13 :
    m9t12_04bbabb_evBoxOk 6 ⟨3735, 3751, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_14 :
    m9t12_04bbabb_evBoxOk 6 ⟨3751, 3767, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_15 :
    m9t12_04bbabb_evBoxOk 6 ⟨3767, 3783, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_16 :
    m9t12_04bbabb_evBoxOk 6 ⟨3783, 3799, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_17 :
    m9t12_04bbabb_evBoxOk 6 ⟨3799, 3815, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_18 :
    m9t12_04bbabb_evBoxOk 6 ⟨3815, 3831, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_19 :
    m9t12_04bbabb_evBoxOk 6 ⟨3831, 3847, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_20 :
    m9t12_04bbabb_evBoxOk 6 ⟨3847, 3863, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_21 :
    m9t12_04bbabb_evBoxOk 6 ⟨3863, 3879, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_22 :
    m9t12_04bbabb_evBoxOk 6 ⟨3879, 3895, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_23 :
    m9t12_04bbabb_evBoxOk 6 ⟨3895, 3911, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_24 :
    m9t12_04bbabb_evBoxOk 6 ⟨3911, 3927, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_25 :
    m9t12_04bbabb_evBoxOk 6 ⟨3927, 3943, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_26 :
    m9t12_04bbabb_evBoxOk 6 ⟨3943, 3959, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_27 :
    m9t12_04bbabb_evBoxOk 6 ⟨3959, 3975, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_28 :
    m9t12_04bbabb_evBoxOk 6 ⟨3975, 3991, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_29 :
    m9t12_04bbabb_evBoxOk 6 ⟨3991, 4007, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_30 :
    m9t12_04bbabb_evBoxOk 6 ⟨4007, 4023, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_31 :
    m9t12_04bbabb_evBoxOk 6 ⟨4023, 4039, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_32 :
    m9t12_04bbabb_evBoxOk 6 ⟨4039, 4055, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_33 :
    m9t12_04bbabb_evBoxOk 6 ⟨4055, 4071, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_34 :
    m9t12_04bbabb_evBoxOk 6 ⟨4071, 4087, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_35 :
    m9t12_04bbabb_evBoxOk 6 ⟨4087, 4103, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_36 :
    m9t12_04bbabb_evBoxOk 6 ⟨4103, 4119, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_37 :
    m9t12_04bbabb_evBoxOk 6 ⟨4119, 4135, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_38 :
    m9t12_04bbabb_evBoxOk 6 ⟨4135, 4151, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_39 :
    m9t12_04bbabb_evBoxOk 6 ⟨4151, 4167, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_40 :
    m9t12_04bbabb_evBoxOk 6 ⟨4167, 4183, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_41 :
    m9t12_04bbabb_evBoxOk 6 ⟨4183, 4199, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_42 :
    m9t12_04bbabb_evBoxOk 6 ⟨4199, 4215, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_43 :
    m9t12_04bbabb_evBoxOk 6 ⟨4215, 4231, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_44 :
    m9t12_04bbabb_evBoxOk 6 ⟨4231, 4247, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_45 :
    m9t12_04bbabb_evBoxOk 6 ⟨4247, 4263, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_46 :
    m9t12_04bbabb_evBoxOk 6 ⟨4263, 4279, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_47 :
    m9t12_04bbabb_evBoxOk 6 ⟨4279, 4295, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_48 :
    m9t12_04bbabb_evBoxOk 6 ⟨4295, 4311, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_49 :
    m9t12_04bbabb_evBoxOk 6 ⟨4311, 4327, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_50 :
    m9t12_04bbabb_evBoxOk 6 ⟨4327, 4343, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_51 :
    m9t12_04bbabb_evBoxOk 6 ⟨4343, 4359, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_52 :
    m9t12_04bbabb_evBoxOk 6 ⟨4359, 4375, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_53 :
    m9t12_04bbabb_evBoxOk 6 ⟨4375, 4391, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_54 :
    m9t12_04bbabb_evBoxOk 6 ⟨4391, 4407, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_55 :
    m9t12_04bbabb_evBoxOk 6 ⟨4407, 4423, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_56 :
    m9t12_04bbabb_evBoxOk 6 ⟨4423, 4439, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_57 :
    m9t12_04bbabb_evBoxOk 6 ⟨4439, 4455, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_58 :
    m9t12_04bbabb_evBoxOk 6 ⟨4455, 4471, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_59 :
    m9t12_04bbabb_evBoxOk 6 ⟨4471, 4487, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_60 :
    m9t12_04bbabb_evBoxOk 6 ⟨4487, 4503, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_61 :
    m9t12_04bbabb_evBoxOk 6 ⟨4503, 4519, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_62 :
    m9t12_04bbabb_evBoxOk 6 ⟨4519, 4535, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_63 :
    m9t12_04bbabb_evBoxOk 6 ⟨4535, 4551, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_64 :
    m9t12_04bbabb_evBoxOk 6 ⟨4551, 4567, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_65 :
    m9t12_04bbabb_evBoxOk 6 ⟨4567, 4583, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_66 :
    m9t12_04bbabb_evBoxOk 6 ⟨4583, 4599, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_67 :
    m9t12_04bbabb_evBoxOk 6 ⟨4599, 4615, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_68 :
    m9t12_04bbabb_evBoxOk 6 ⟨4615, 4631, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_69 :
    m9t12_04bbabb_evBoxOk 6 ⟨4631, 4647, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_70 :
    m9t12_04bbabb_evBoxOk 6 ⟨4647, 4663, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_71 :
    m9t12_04bbabb_evBoxOk 6 ⟨4663, 4679, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_72 :
    m9t12_04bbabb_evBoxOk 6 ⟨4679, 4695, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_73 :
    m9t12_04bbabb_evBoxOk 6 ⟨4695, 4711, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_74 :
    m9t12_04bbabb_evBoxOk 6 ⟨4711, 4727, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_75 :
    m9t12_04bbabb_evBoxOk 6 ⟨4727, 4743, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_76 :
    m9t12_04bbabb_evBoxOk 6 ⟨4743, 4759, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_77 :
    m9t12_04bbabb_evBoxOk 6 ⟨4759, 4775, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_78 :
    m9t12_04bbabb_evBoxOk 6 ⟨4775, 4791, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_79 :
    m9t12_04bbabb_evBoxOk 6 ⟨4791, 4807, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_80 :
    m9t12_04bbabb_evBoxOk 6 ⟨4807, 4823, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_81 :
    m9t12_04bbabb_evBoxOk 6 ⟨4823, 4839, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_82 :
    m9t12_04bbabb_evBoxOk 6 ⟨4839, 4855, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_83 :
    m9t12_04bbabb_evBoxOk 6 ⟨4855, 4863, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_84 :
    m9t12_04bbabb_evBoxOk 6 ⟨4863, 4871, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_85 :
    m9t12_04bbabb_evBoxOk 6 ⟨4871, 4879, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_86 :
    m9t12_04bbabb_evBoxOk 6 ⟨4879, 4887, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_87 :
    m9t12_04bbabb_evBoxOk 6 ⟨4887, 4895, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_88 :
    m9t12_04bbabb_evBoxOk 6 ⟨4895, 4903, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_89 :
    m9t12_04bbabb_evBoxOk 6 ⟨4903, 4911, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_90 :
    m9t12_04bbabb_evBoxOk 6 ⟨4911, 4919, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_91 :
    m9t12_04bbabb_evBoxOk 6 ⟨4919, 4927, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_92 :
    m9t12_04bbabb_evBoxOk 6 ⟨4927, 4935, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_93 :
    m9t12_04bbabb_evBoxOk 6 ⟨4935, 4943, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_94 :
    m9t12_04bbabb_evBoxOk 6 ⟨4943, 4951, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_95 :
    m9t12_04bbabb_evBoxOk 6 ⟨4951, 4959, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_96 :
    m9t12_04bbabb_evBoxOk 6 ⟨4959, 4967, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_97 :
    m9t12_04bbabb_evBoxOk 6 ⟨4967, 4975, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_98 :
    m9t12_04bbabb_evBoxOk 6 ⟨4975, 4983, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_99 :
    m9t12_04bbabb_evBoxOk 6 ⟨4983, 4991, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_100 :
    m9t12_04bbabb_evBoxOk 6 ⟨4991, 4999, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_101 :
    m9t12_04bbabb_evBoxOk 6 ⟨4999, 5007, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_102 :
    m9t12_04bbabb_evBoxOk 6 ⟨5007, 5015, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_103 :
    m9t12_04bbabb_evBoxOk 6 ⟨5015, 5023, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_104 :
    m9t12_04bbabb_evBoxOk 6 ⟨5023, 5031, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_105 :
    m9t12_04bbabb_evBoxOk 6 ⟨5031, 5039, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_106 :
    m9t12_04bbabb_evBoxOk 6 ⟨5039, 5047, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_107 :
    m9t12_04bbabb_evBoxOk 6 ⟨5047, 5055, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_108 :
    m9t12_04bbabb_evBoxOk 6 ⟨5055, 5063, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_109 :
    m9t12_04bbabb_evBoxOk 6 ⟨5063, 5071, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_110 :
    m9t12_04bbabb_evBoxOk 6 ⟨5071, 5079, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_111 :
    m9t12_04bbabb_evBoxOk 6 ⟨5079, 5087, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_112 :
    m9t12_04bbabb_evBoxOk 6 ⟨5087, 5095, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_113 :
    m9t12_04bbabb_evBoxOk 6 ⟨5095, 5103, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_114 :
    m9t12_04bbabb_evBoxOk 6 ⟨5103, 5111, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_115 :
    m9t12_04bbabb_evBoxOk 6 ⟨5111, 5119, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_116 :
    m9t12_04bbabb_evBoxOk 6 ⟨5119, 5127, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_117 :
    m9t12_04bbabb_evBoxOk 6 ⟨5127, 5135, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_118 :
    m9t12_04bbabb_evBoxOk 6 ⟨5135, 5143, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_119 :
    m9t12_04bbabb_evBoxOk 6 ⟨5143, 5151, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_120 :
    m9t12_04bbabb_evBoxOk 6 ⟨5151, 5159, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_121 :
    m9t12_04bbabb_evBoxOk 6 ⟨5159, 5167, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_122 :
    m9t12_04bbabb_evBoxOk 6 ⟨5167, 5175, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_123 :
    m9t12_04bbabb_evBoxOk 6 ⟨5175, 5183, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_124 :
    m9t12_04bbabb_evBoxOk 6 ⟨5183, 5191, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_125 :
    m9t12_04bbabb_evBoxOk 6 ⟨5191, 5199, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_126 :
    m9t12_04bbabb_evBoxOk 6 ⟨5199, 5207, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_127 :
    m9t12_04bbabb_evBoxOk 6 ⟨5207, 5215, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_128 :
    m9t12_04bbabb_evBoxOk 6 ⟨5215, 5223, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_129 :
    m9t12_04bbabb_evBoxOk 6 ⟨5223, 5231, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_130 :
    m9t12_04bbabb_evBoxOk 6 ⟨5231, 5239, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_131 :
    m9t12_04bbabb_evBoxOk 6 ⟨5239, 5247, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_132 :
    m9t12_04bbabb_evBoxOk 6 ⟨5247, 5255, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_133 :
    m9t12_04bbabb_evBoxOk 6 ⟨5255, 5263, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_134 :
    m9t12_04bbabb_evBoxOk 6 ⟨5263, 5271, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_135 :
    m9t12_04bbabb_evBoxOk 6 ⟨5271, 5279, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_136 :
    m9t12_04bbabb_evBoxOk 6 ⟨5279, 5287, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_137 :
    m9t12_04bbabb_evBoxOk 6 ⟨5287, 5295, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_138 :
    m9t12_04bbabb_evBoxOk 6 ⟨5295, 5303, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_139 :
    m9t12_04bbabb_evBoxOk 6 ⟨5303, 5311, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_140 :
    m9t12_04bbabb_evBoxOk 6 ⟨5311, 5319, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_141 :
    m9t12_04bbabb_evBoxOk 6 ⟨5319, 5327, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_142 :
    m9t12_04bbabb_evBoxOk 6 ⟨5327, 5335, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_143 :
    m9t12_04bbabb_evBoxOk 6 ⟨5335, 5343, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_144 :
    m9t12_04bbabb_evBoxOk 6 ⟨5343, 5351, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_145 :
    m9t12_04bbabb_evBoxOk 6 ⟨5351, 5359, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_146 :
    m9t12_04bbabb_evBoxOk 6 ⟨5359, 5367, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_147 :
    m9t12_04bbabb_evBoxOk 6 ⟨5367, 5375, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_148 :
    m9t12_04bbabb_evBoxOk 6 ⟨5375, 5383, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_149 :
    m9t12_04bbabb_evBoxOk 6 ⟨5383, 5391, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_150 :
    m9t12_04bbabb_evBoxOk 6 ⟨5391, 5399, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_151 :
    m9t12_04bbabb_evBoxOk 6 ⟨5399, 5407, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_152 :
    m9t12_04bbabb_evBoxOk 6 ⟨5407, 5415, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_153 :
    m9t12_04bbabb_evBoxOk 6 ⟨5415, 5423, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_154 :
    m9t12_04bbabb_evBoxOk 6 ⟨5423, 5431, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_155 :
    m9t12_04bbabb_evBoxOk 6 ⟨5431, 5439, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_156 :
    m9t12_04bbabb_evBoxOk 6 ⟨5439, 5447, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_157 :
    m9t12_04bbabb_evBoxOk 6 ⟨5447, 5455, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_158 :
    m9t12_04bbabb_evBoxOk 6 ⟨5455, 5463, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_159 :
    m9t12_04bbabb_evBoxOk 6 ⟨5463, 5471, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_160 :
    m9t12_04bbabb_evBoxOk 6 ⟨5471, 5479, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_161 :
    m9t12_04bbabb_evBoxOk 6 ⟨5479, 5487, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_162 :
    m9t12_04bbabb_evBoxOk 6 ⟨5487, 5495, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_163 :
    m9t12_04bbabb_evBoxOk 6 ⟨5495, 5503, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_164 :
    m9t12_04bbabb_evBoxOk 6 ⟨5503, 5511, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_165 :
    m9t12_04bbabb_evBoxOk 6 ⟨5511, 5519, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_166 :
    m9t12_04bbabb_evBoxOk 6 ⟨5519, 5527, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_167 :
    m9t12_04bbabb_evBoxOk 6 ⟨5527, 5535, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_168 :
    m9t12_04bbabb_evBoxOk 6 ⟨5535, 5543, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_169 :
    m9t12_04bbabb_evBoxOk 6 ⟨5543, 5551, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_170 :
    m9t12_04bbabb_evBoxOk 6 ⟨5551, 5559, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_171 :
    m9t12_04bbabb_evBoxOk 6 ⟨5559, 5567, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_172 :
    m9t12_04bbabb_evBoxOk 6 ⟨5567, 5575, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_173 :
    m9t12_04bbabb_evBoxOk 6 ⟨5575, 5583, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_174 :
    m9t12_04bbabb_evBoxOk 6 ⟨5583, 5591, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_175 :
    m9t12_04bbabb_evBoxOk 6 ⟨5591, 5599, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_176 :
    m9t12_04bbabb_evBoxOk 6 ⟨5599, 5607, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_177 :
    m9t12_04bbabb_evBoxOk 6 ⟨5607, 5615, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_178 :
    m9t12_04bbabb_evBoxOk 6 ⟨5615, 5623, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_179 :
    m9t12_04bbabb_evBoxOk 6 ⟨5623, 5631, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_180 :
    m9t12_04bbabb_evBoxOk 6 ⟨5631, 5639, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_181 :
    m9t12_04bbabb_evBoxOk 6 ⟨5639, 5647, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_182 :
    m9t12_04bbabb_evBoxOk 6 ⟨5647, 5655, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_183 :
    m9t12_04bbabb_evBoxOk 6 ⟨5655, 5663, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_184 :
    m9t12_04bbabb_evBoxOk 6 ⟨5663, 5679, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_185 :
    m9t12_04bbabb_evBoxOk 6 ⟨5679, 5695, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_186 :
    m9t12_04bbabb_evBoxOk 6 ⟨5695, 5711, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_187 :
    m9t12_04bbabb_evBoxOk 6 ⟨5711, 5727, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_188 :
    m9t12_04bbabb_evBoxOk 6 ⟨5727, 5743, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_189 :
    m9t12_04bbabb_evBoxOk 6 ⟨5743, 5759, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_190 :
    m9t12_04bbabb_evBoxOk 6 ⟨5759, 5775, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_191 :
    m9t12_04bbabb_evBoxOk 6 ⟨5775, 5791, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_192 :
    m9t12_04bbabb_evBoxOk 6 ⟨5791, 5807, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_193 :
    m9t12_04bbabb_evBoxOk 6 ⟨5807, 5823, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_194 :
    m9t12_04bbabb_evBoxOk 6 ⟨5823, 5839, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_195 :
    m9t12_04bbabb_evBoxOk 6 ⟨5839, 5855, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_196 :
    m9t12_04bbabb_evBoxOk 6 ⟨5855, 5871, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_197 :
    m9t12_04bbabb_evBoxOk 6 ⟨5871, 5887, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_198 :
    m9t12_04bbabb_evBoxOk 6 ⟨5887, 5903, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_199 :
    m9t12_04bbabb_evBoxOk 6 ⟨5903, 5919, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_200 :
    m9t12_04bbabb_evBoxOk 6 ⟨5919, 5935, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_201 :
    m9t12_04bbabb_evBoxOk 6 ⟨5935, 5951, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_202 :
    m9t12_04bbabb_evBoxOk 6 ⟨5951, 5967, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_203 :
    m9t12_04bbabb_evBoxOk 6 ⟨5967, 5983, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_204 :
    m9t12_04bbabb_evBoxOk 6 ⟨5983, 5999, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_205 :
    m9t12_04bbabb_evBoxOk 6 ⟨5999, 6015, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_206 :
    m9t12_04bbabb_evBoxOk 6 ⟨6015, 6031, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_207 :
    m9t12_04bbabb_evBoxOk 6 ⟨6031, 6047, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_208 :
    m9t12_04bbabb_evBoxOk 6 ⟨6047, 6063, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_209 :
    m9t12_04bbabb_evBoxOk 6 ⟨6063, 6079, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_210 :
    m9t12_04bbabb_evBoxOk 6 ⟨6079, 6095, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_211 :
    m9t12_04bbabb_evBoxOk 6 ⟨6095, 6111, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_212 :
    m9t12_04bbabb_evBoxOk 6 ⟨6111, 6127, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_213 :
    m9t12_04bbabb_evBoxOk 6 ⟨6127, 6143, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_214 :
    m9t12_04bbabb_evBoxOk 6 ⟨6143, 6159, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_215 :
    m9t12_04bbabb_evBoxOk 6 ⟨6159, 6175, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_216 :
    m9t12_04bbabb_evBoxOk 6 ⟨6175, 6191, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_217 :
    m9t12_04bbabb_evBoxOk 6 ⟨6191, 6207, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_218 :
    m9t12_04bbabb_evBoxOk 6 ⟨6207, 6223, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_219 :
    m9t12_04bbabb_evBoxOk 6 ⟨6223, 6239, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_220 :
    m9t12_04bbabb_evBoxOk 6 ⟨6239, 6255, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_221 :
    m9t12_04bbabb_evBoxOk 6 ⟨6255, 6271, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_222 :
    m9t12_04bbabb_evBoxOk 6 ⟨6271, 6287, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_223 :
    m9t12_04bbabb_evBoxOk 6 ⟨6287, 6303, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_224 :
    m9t12_04bbabb_evBoxOk 6 ⟨6303, 6335, 512, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_225 :
    m9t12_04bbabb_evBoxOk 6 ⟨6335, 6367, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_226 :
    m9t12_04bbabb_evBoxOk 6 ⟨6367, 6399, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_227 :
    m9t12_04bbabb_evBoxOk 6 ⟨6399, 6431, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_228 :
    m9t12_04bbabb_evBoxOk 6 ⟨6431, 6463, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_229 :
    m9t12_04bbabb_evBoxOk 6 ⟨6463, 6495, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_230 :
    m9t12_04bbabb_evBoxOk 6 ⟨6495, 6527, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_231 :
    m9t12_04bbabb_evBoxOk 6 ⟨6527, 6559, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_232 :
    m9t12_04bbabb_evBoxOk 6 ⟨6559, 6591, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_233 :
    m9t12_04bbabb_evBoxOk 6 ⟨6591, 6623, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_234 :
    m9t12_04bbabb_evBoxOk 6 ⟨6623, 6655, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_235 :
    m9t12_04bbabb_evBoxOk 6 ⟨6655, 6687, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_236 :
    m9t12_04bbabb_evBoxOk 6 ⟨6687, 6719, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_237 :
    m9t12_04bbabb_evBoxOk 6 ⟨6719, 6751, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_238 :
    m9t12_04bbabb_evBoxOk 6 ⟨6751, 6783, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_239 :
    m9t12_04bbabb_evBoxOk 6 ⟨6783, 6815, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_240 :
    m9t12_04bbabb_evBoxOk 6 ⟨6815, 6847, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_241 :
    m9t12_04bbabb_evBoxOk 6 ⟨6847, 6879, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_242 :
    m9t12_04bbabb_evBoxOk 6 ⟨6879, 6911, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_243 :
    m9t12_04bbabb_evBoxOk 6 ⟨6911, 6975, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_244 :
    m9t12_04bbabb_evBoxOk 6 ⟨6975, 7039, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_245 :
    m9t12_04bbabb_evBoxOk 6 ⟨7039, 7103, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_246 :
    m9t12_04bbabb_evBoxOk 6 ⟨7103, 7167, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_247 :
    m9t12_04bbabb_evBoxOk 6 ⟨7167, 7231, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_248 :
    m9t12_04bbabb_evBoxOk 6 ⟨7231, 7295, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_249 :
    m9t12_04bbabb_evBoxOk 6 ⟨7295, 7359, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_250 :
    m9t12_04bbabb_evBoxOk 6 ⟨7359, 7423, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_251 :
    m9t12_04bbabb_evBoxOk 6 ⟨7423, 7487, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_252 :
    m9t12_04bbabb_evBoxOk 6 ⟨7487, 7551, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_253 :
    m9t12_04bbabb_evBoxOk 6 ⟨7551, 7615, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_254 :
    m9t12_04bbabb_evBoxOk 6 ⟨7615, 7679, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_255 :
    m9t12_04bbabb_evBoxOk 6 ⟨7679, 7743, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_256 :
    m9t12_04bbabb_evBoxOk 6 ⟨7743, 7807, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_257 :
    m9t12_04bbabb_evBoxOk 6 ⟨7807, 7871, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_258 :
    m9t12_04bbabb_evBoxOk 6 ⟨7871, 7935, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_259 :
    m9t12_04bbabb_evBoxOk 6 ⟨7935, 8063, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_260 :
    m9t12_04bbabb_evBoxOk 6 ⟨8063, 8191, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_261 :
    m9t12_04bbabb_evBoxOk 6 ⟨8191, 8319, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_262 :
    m9t12_04bbabb_evBoxOk 6 ⟨8319, 8447, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_263 :
    m9t12_04bbabb_evBoxOk 6 ⟨8447, 8575, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_264 :
    m9t12_04bbabb_evBoxOk 6 ⟨8575, 8703, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_265 :
    m9t12_04bbabb_evBoxOk 6 ⟨8703, 8831, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_266 :
    m9t12_04bbabb_evBoxOk 6 ⟨8831, 8959, 512, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_267 :
    m9t12_04bbabb_evBoxOk 6 ⟨8959, 9087, 512, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_268 :
    m9t12_04bbabb_evBoxOk 6 ⟨9087, 9215, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_269 :
    m9t12_04bbabb_evBoxOk 6 ⟨9215, 9343, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_270 :
    m9t12_04bbabb_evBoxOk 6 ⟨9343, 9471, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_271 :
    m9t12_04bbabb_evBoxOk 6 ⟨9471, 9599, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_272 :
    m9t12_04bbabb_evBoxOk 6 ⟨9599, 9727, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_273 :
    m9t12_04bbabb_evBoxOk 6 ⟨9727, 9855, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_274 :
    m9t12_04bbabb_evBoxOk 6 ⟨9855, 9983, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_275 :
    m9t12_04bbabb_evBoxOk 6 ⟨9983, 10239, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_276 :
    m9t12_04bbabb_evBoxOk 6 ⟨10239, 10495, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_277 :
    m9t12_04bbabb_evBoxOk 6 ⟨10495, 10751, 512, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_278 :
    m9t12_04bbabb_evBoxOk 6 ⟨10751, 11007, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_279 :
    m9t12_04bbabb_evBoxOk 6 ⟨11007, 11263, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_280 :
    m9t12_04bbabb_evBoxOk 6 ⟨11263, 11519, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_281 :
    m9t12_04bbabb_evBoxOk 6 ⟨11519, 11775, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_282 :
    m9t12_04bbabb_evBoxOk 6 ⟨11775, 12031, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_283 :
    m9t12_04bbabb_evBoxOk 6 ⟨12031, 12287, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_284 :
    m9t12_04bbabb_evBoxOk 6 ⟨12287, 12543, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_285 :
    m9t12_04bbabb_evBoxOk 6 ⟨12543, 12799, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_286 :
    m9t12_04bbabb_evBoxOk 6 ⟨12799, 13055, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_287 :
    m9t12_04bbabb_evBoxOk 6 ⟨13055, 13311, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_288 :
    m9t12_04bbabb_evBoxOk 6 ⟨13311, 13567, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_289 :
    m9t12_04bbabb_evBoxOk 6 ⟨13567, 13823, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_290 :
    m9t12_04bbabb_evBoxOk 6 ⟨13823, 14079, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_291 :
    m9t12_04bbabb_evBoxOk 6 ⟨14079, 14335, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_292 :
    m9t12_04bbabb_evBoxOk 6 ⟨14335, 14847, 512, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_293 :
    m9t12_04bbabb_evBoxOk 6 ⟨14847, 15359, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_294 :
    m9t12_04bbabb_evBoxOk 6 ⟨15359, 15871, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_295 :
    m9t12_04bbabb_evBoxOk 6 ⟨15871, 16383, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_296 :
    m9t12_04bbabb_evBoxOk 6 ⟨16383, 16895, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_297 :
    m9t12_04bbabb_evBoxOk 6 ⟨16895, 17407, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_298 :
    m9t12_04bbabb_evBoxOk 6 ⟨17407, 17919, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_299 :
    m9t12_04bbabb_evBoxOk 6 ⟨17919, 18431, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_300 :
    m9t12_04bbabb_evBoxOk 6 ⟨18431, 18943, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_301 :
    m9t12_04bbabb_evBoxOk 6 ⟨18943, 19455, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_302 :
    m9t12_04bbabb_evBoxOk 6 ⟨19455, 19967, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_303 :
    m9t12_04bbabb_evBoxOk 6 ⟨19967, 20479, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_304 :
    m9t12_04bbabb_evBoxOk 6 ⟨20479, 20991, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_305 :
    m9t12_04bbabb_evBoxOk 6 ⟨20991, 21503, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_306 :
    m9t12_04bbabb_evBoxOk 6 ⟨21503, 22015, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_307 :
    m9t12_04bbabb_evBoxOk 6 ⟨22015, 22527, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_308 :
    m9t12_04bbabb_evBoxOk 6 ⟨22527, 23039, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_309 :
    m9t12_04bbabb_evBoxOk 6 ⟨23039, 23551, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_310 :
    m9t12_04bbabb_evBoxOk 6 ⟨23551, 24063, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_311 :
    m9t12_04bbabb_evBoxOk 6 ⟨24063, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      4487 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      7 1 (m9t12_04bbabb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_59 <|
  hr
private theorem m9t12_04bbabb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      5151 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      4487 512 (m9t12_04bbabb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_119 <|
  hr
private theorem m9t12_04bbabb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      5631 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      5151 512 (m9t12_04bbabb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_179 <|
  hr
private theorem m9t12_04bbabb_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      6815 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      5631 512 (m9t12_04bbabb_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_239 <|
  hr
private theorem m9t12_04bbabb_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      18431 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      6815 512 (m9t12_04bbabb_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_299 <|
  hr
private theorem m9t12_04bbabb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      18431 512 m9t12_04bbabb_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_ev6_311 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t12_04bbabb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      6 48 1
      7 1 m9t12_04bbabb_ev6_boxes = true :=
  m9t12_04bbabb_ev6_ok_s0 <|
  m9t12_04bbabb_ev6_ok_s1 <|
  m9t12_04bbabb_ev6_ok_s2 <|
  m9t12_04bbabb_ev6_ok_s3 <|
  m9t12_04bbabb_ev6_ok_s4 <|
  m9t12_04bbabb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
