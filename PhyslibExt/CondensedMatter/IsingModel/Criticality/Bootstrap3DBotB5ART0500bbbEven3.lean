/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbbCore

/-!
# Mixed Even Chunk 3 for `[0.51805,0.5184]x[1.383146,1.3835]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b5art5_00bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bbb_ev6_0 :
    b5art5_00bbb_evBoxOk 6 ⟨3584, 3585, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_1 :
    b5art5_00bbb_evBoxOk 6 ⟨3585, 3587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_2 :
    b5art5_00bbb_evBoxOk 6 ⟨3587, 3591, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_3 :
    b5art5_00bbb_evBoxOk 6 ⟨3591, 3595, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_4 :
    b5art5_00bbb_evBoxOk 6 ⟨3595, 3603, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_5 :
    b5art5_00bbb_evBoxOk 6 ⟨3603, 3611, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_6 :
    b5art5_00bbb_evBoxOk 6 ⟨3611, 3619, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_7 :
    b5art5_00bbb_evBoxOk 6 ⟨3619, 3627, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_8 :
    b5art5_00bbb_evBoxOk 6 ⟨3627, 3635, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_9 :
    b5art5_00bbb_evBoxOk 6 ⟨3635, 3643, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_10 :
    b5art5_00bbb_evBoxOk 6 ⟨3643, 3651, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_11 :
    b5art5_00bbb_evBoxOk 6 ⟨3651, 3659, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_12 :
    b5art5_00bbb_evBoxOk 6 ⟨3659, 3675, 512, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_13 :
    b5art5_00bbb_evBoxOk 6 ⟨3675, 3691, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_14 :
    b5art5_00bbb_evBoxOk 6 ⟨3691, 3707, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_15 :
    b5art5_00bbb_evBoxOk 6 ⟨3707, 3723, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_16 :
    b5art5_00bbb_evBoxOk 6 ⟨3723, 3739, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_17 :
    b5art5_00bbb_evBoxOk 6 ⟨3739, 3755, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_18 :
    b5art5_00bbb_evBoxOk 6 ⟨3755, 3771, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_19 :
    b5art5_00bbb_evBoxOk 6 ⟨3771, 3787, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_20 :
    b5art5_00bbb_evBoxOk 6 ⟨3787, 3803, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_21 :
    b5art5_00bbb_evBoxOk 6 ⟨3803, 3819, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_22 :
    b5art5_00bbb_evBoxOk 6 ⟨3819, 3835, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_23 :
    b5art5_00bbb_evBoxOk 6 ⟨3835, 3851, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_24 :
    b5art5_00bbb_evBoxOk 6 ⟨3851, 3867, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_25 :
    b5art5_00bbb_evBoxOk 6 ⟨3867, 3883, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_26 :
    b5art5_00bbb_evBoxOk 6 ⟨3883, 3899, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_27 :
    b5art5_00bbb_evBoxOk 6 ⟨3899, 3915, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_28 :
    b5art5_00bbb_evBoxOk 6 ⟨3915, 3931, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_29 :
    b5art5_00bbb_evBoxOk 6 ⟨3931, 3947, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_30 :
    b5art5_00bbb_evBoxOk 6 ⟨3947, 3963, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_31 :
    b5art5_00bbb_evBoxOk 6 ⟨3963, 3979, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_32 :
    b5art5_00bbb_evBoxOk 6 ⟨3979, 3995, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_33 :
    b5art5_00bbb_evBoxOk 6 ⟨3995, 4011, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_34 :
    b5art5_00bbb_evBoxOk 6 ⟨4011, 4027, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_35 :
    b5art5_00bbb_evBoxOk 6 ⟨4027, 4043, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_36 :
    b5art5_00bbb_evBoxOk 6 ⟨4043, 4059, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_37 :
    b5art5_00bbb_evBoxOk 6 ⟨4059, 4075, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_38 :
    b5art5_00bbb_evBoxOk 6 ⟨4075, 4091, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_39 :
    b5art5_00bbb_evBoxOk 6 ⟨4091, 4107, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_40 :
    b5art5_00bbb_evBoxOk 6 ⟨4107, 4123, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_41 :
    b5art5_00bbb_evBoxOk 6 ⟨4123, 4139, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_42 :
    b5art5_00bbb_evBoxOk 6 ⟨4139, 4155, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_43 :
    b5art5_00bbb_evBoxOk 6 ⟨4155, 4171, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_44 :
    b5art5_00bbb_evBoxOk 6 ⟨4171, 4187, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_45 :
    b5art5_00bbb_evBoxOk 6 ⟨4187, 4203, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_46 :
    b5art5_00bbb_evBoxOk 6 ⟨4203, 4219, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_47 :
    b5art5_00bbb_evBoxOk 6 ⟨4219, 4235, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_48 :
    b5art5_00bbb_evBoxOk 6 ⟨4235, 4251, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_49 :
    b5art5_00bbb_evBoxOk 6 ⟨4251, 4267, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_50 :
    b5art5_00bbb_evBoxOk 6 ⟨4267, 4283, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_51 :
    b5art5_00bbb_evBoxOk 6 ⟨4283, 4299, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_52 :
    b5art5_00bbb_evBoxOk 6 ⟨4299, 4315, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_53 :
    b5art5_00bbb_evBoxOk 6 ⟨4315, 4331, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_54 :
    b5art5_00bbb_evBoxOk 6 ⟨4331, 4347, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_55 :
    b5art5_00bbb_evBoxOk 6 ⟨4347, 4363, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_56 :
    b5art5_00bbb_evBoxOk 6 ⟨4363, 4379, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_57 :
    b5art5_00bbb_evBoxOk 6 ⟨4379, 4395, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_58 :
    b5art5_00bbb_evBoxOk 6 ⟨4395, 4411, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_59 :
    b5art5_00bbb_evBoxOk 6 ⟨4411, 4427, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_60 :
    b5art5_00bbb_evBoxOk 6 ⟨4427, 4443, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_61 :
    b5art5_00bbb_evBoxOk 6 ⟨4443, 4459, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_62 :
    b5art5_00bbb_evBoxOk 6 ⟨4459, 4475, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_63 :
    b5art5_00bbb_evBoxOk 6 ⟨4475, 4491, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_64 :
    b5art5_00bbb_evBoxOk 6 ⟨4491, 4507, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_65 :
    b5art5_00bbb_evBoxOk 6 ⟨4507, 4523, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_66 :
    b5art5_00bbb_evBoxOk 6 ⟨4523, 4539, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_67 :
    b5art5_00bbb_evBoxOk 6 ⟨4539, 4555, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_68 :
    b5art5_00bbb_evBoxOk 6 ⟨4555, 4571, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_69 :
    b5art5_00bbb_evBoxOk 6 ⟨4571, 4587, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_70 :
    b5art5_00bbb_evBoxOk 6 ⟨4587, 4603, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_71 :
    b5art5_00bbb_evBoxOk 6 ⟨4603, 4619, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_72 :
    b5art5_00bbb_evBoxOk 6 ⟨4619, 4635, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_73 :
    b5art5_00bbb_evBoxOk 6 ⟨4635, 4651, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_74 :
    b5art5_00bbb_evBoxOk 6 ⟨4651, 4667, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_75 :
    b5art5_00bbb_evBoxOk 6 ⟨4667, 4683, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_76 :
    b5art5_00bbb_evBoxOk 6 ⟨4683, 4699, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_77 :
    b5art5_00bbb_evBoxOk 6 ⟨4699, 4715, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_78 :
    b5art5_00bbb_evBoxOk 6 ⟨4715, 4731, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_79 :
    b5art5_00bbb_evBoxOk 6 ⟨4731, 4747, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_80 :
    b5art5_00bbb_evBoxOk 6 ⟨4747, 4763, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_81 :
    b5art5_00bbb_evBoxOk 6 ⟨4763, 4779, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_82 :
    b5art5_00bbb_evBoxOk 6 ⟨4779, 4795, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_83 :
    b5art5_00bbb_evBoxOk 6 ⟨4795, 4811, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_84 :
    b5art5_00bbb_evBoxOk 6 ⟨4811, 4827, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_85 :
    b5art5_00bbb_evBoxOk 6 ⟨4827, 4835, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_86 :
    b5art5_00bbb_evBoxOk 6 ⟨4835, 4843, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_87 :
    b5art5_00bbb_evBoxOk 6 ⟨4843, 4851, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_88 :
    b5art5_00bbb_evBoxOk 6 ⟨4851, 4859, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_89 :
    b5art5_00bbb_evBoxOk 6 ⟨4859, 4867, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_90 :
    b5art5_00bbb_evBoxOk 6 ⟨4867, 4875, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_91 :
    b5art5_00bbb_evBoxOk 6 ⟨4875, 4883, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_92 :
    b5art5_00bbb_evBoxOk 6 ⟨4883, 4891, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_93 :
    b5art5_00bbb_evBoxOk 6 ⟨4891, 4899, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_94 :
    b5art5_00bbb_evBoxOk 6 ⟨4899, 4907, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_95 :
    b5art5_00bbb_evBoxOk 6 ⟨4907, 4915, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_96 :
    b5art5_00bbb_evBoxOk 6 ⟨4915, 4923, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_97 :
    b5art5_00bbb_evBoxOk 6 ⟨4923, 4931, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_98 :
    b5art5_00bbb_evBoxOk 6 ⟨4931, 4939, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_99 :
    b5art5_00bbb_evBoxOk 6 ⟨4939, 4947, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_100 :
    b5art5_00bbb_evBoxOk 6 ⟨4947, 4951, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_101 :
    b5art5_00bbb_evBoxOk 6 ⟨4951, 4955, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_102 :
    b5art5_00bbb_evBoxOk 6 ⟨4955, 4959, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_103 :
    b5art5_00bbb_evBoxOk 6 ⟨4959, 4963, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_104 :
    b5art5_00bbb_evBoxOk 6 ⟨4963, 4967, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_105 :
    b5art5_00bbb_evBoxOk 6 ⟨4967, 4971, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_106 :
    b5art5_00bbb_evBoxOk 6 ⟨4971, 4975, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_107 :
    b5art5_00bbb_evBoxOk 6 ⟨4975, 4979, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_108 :
    b5art5_00bbb_evBoxOk 6 ⟨4979, 4983, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_109 :
    b5art5_00bbb_evBoxOk 6 ⟨4983, 4987, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_110 :
    b5art5_00bbb_evBoxOk 6 ⟨4987, 4991, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_111 :
    b5art5_00bbb_evBoxOk 6 ⟨4991, 4995, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_112 :
    b5art5_00bbb_evBoxOk 6 ⟨4995, 4999, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_113 :
    b5art5_00bbb_evBoxOk 6 ⟨4999, 5003, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_114 :
    b5art5_00bbb_evBoxOk 6 ⟨5003, 5007, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_115 :
    b5art5_00bbb_evBoxOk 6 ⟨5007, 5011, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_116 :
    b5art5_00bbb_evBoxOk 6 ⟨5011, 5015, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_117 :
    b5art5_00bbb_evBoxOk 6 ⟨5015, 5019, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_118 :
    b5art5_00bbb_evBoxOk 6 ⟨5019, 5023, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_119 :
    b5art5_00bbb_evBoxOk 6 ⟨5023, 5027, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_120 :
    b5art5_00bbb_evBoxOk 6 ⟨5027, 5031, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_121 :
    b5art5_00bbb_evBoxOk 6 ⟨5031, 5035, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_122 :
    b5art5_00bbb_evBoxOk 6 ⟨5035, 5039, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_123 :
    b5art5_00bbb_evBoxOk 6 ⟨5039, 5043, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_124 :
    b5art5_00bbb_evBoxOk 6 ⟨5043, 5047, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_125 :
    b5art5_00bbb_evBoxOk 6 ⟨5047, 5051, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_126 :
    b5art5_00bbb_evBoxOk 6 ⟨5051, 5055, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_127 :
    b5art5_00bbb_evBoxOk 6 ⟨5055, 5059, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_128 :
    b5art5_00bbb_evBoxOk 6 ⟨5059, 5063, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_129 :
    b5art5_00bbb_evBoxOk 6 ⟨5063, 5067, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_130 :
    b5art5_00bbb_evBoxOk 6 ⟨5067, 5075, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_131 :
    b5art5_00bbb_evBoxOk 6 ⟨5075, 5083, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_132 :
    b5art5_00bbb_evBoxOk 6 ⟨5083, 5091, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_133 :
    b5art5_00bbb_evBoxOk 6 ⟨5091, 5099, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_134 :
    b5art5_00bbb_evBoxOk 6 ⟨5099, 5107, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_135 :
    b5art5_00bbb_evBoxOk 6 ⟨5107, 5115, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_136 :
    b5art5_00bbb_evBoxOk 6 ⟨5115, 5123, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_137 :
    b5art5_00bbb_evBoxOk 6 ⟨5123, 5131, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_138 :
    b5art5_00bbb_evBoxOk 6 ⟨5131, 5139, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_139 :
    b5art5_00bbb_evBoxOk 6 ⟨5139, 5147, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_140 :
    b5art5_00bbb_evBoxOk 6 ⟨5147, 5155, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_141 :
    b5art5_00bbb_evBoxOk 6 ⟨5155, 5163, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_142 :
    b5art5_00bbb_evBoxOk 6 ⟨5163, 5171, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_143 :
    b5art5_00bbb_evBoxOk 6 ⟨5171, 5179, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_144 :
    b5art5_00bbb_evBoxOk 6 ⟨5179, 5187, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_145 :
    b5art5_00bbb_evBoxOk 6 ⟨5187, 5195, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_146 :
    b5art5_00bbb_evBoxOk 6 ⟨5195, 5211, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_147 :
    b5art5_00bbb_evBoxOk 6 ⟨5211, 5227, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_148 :
    b5art5_00bbb_evBoxOk 6 ⟨5227, 5243, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_149 :
    b5art5_00bbb_evBoxOk 6 ⟨5243, 5259, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_150 :
    b5art5_00bbb_evBoxOk 6 ⟨5259, 5275, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_151 :
    b5art5_00bbb_evBoxOk 6 ⟨5275, 5291, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_152 :
    b5art5_00bbb_evBoxOk 6 ⟨5291, 5307, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_153 :
    b5art5_00bbb_evBoxOk 6 ⟨5307, 5323, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_154 :
    b5art5_00bbb_evBoxOk 6 ⟨5323, 5339, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_155 :
    b5art5_00bbb_evBoxOk 6 ⟨5339, 5355, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_156 :
    b5art5_00bbb_evBoxOk 6 ⟨5355, 5371, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_157 :
    b5art5_00bbb_evBoxOk 6 ⟨5371, 5387, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_158 :
    b5art5_00bbb_evBoxOk 6 ⟨5387, 5403, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_159 :
    b5art5_00bbb_evBoxOk 6 ⟨5403, 5419, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_160 :
    b5art5_00bbb_evBoxOk 6 ⟨5419, 5435, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_161 :
    b5art5_00bbb_evBoxOk 6 ⟨5435, 5451, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_162 :
    b5art5_00bbb_evBoxOk 6 ⟨5451, 5467, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_163 :
    b5art5_00bbb_evBoxOk 6 ⟨5467, 5483, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_164 :
    b5art5_00bbb_evBoxOk 6 ⟨5483, 5499, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_165 :
    b5art5_00bbb_evBoxOk 6 ⟨5499, 5515, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_166 :
    b5art5_00bbb_evBoxOk 6 ⟨5515, 5531, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_167 :
    b5art5_00bbb_evBoxOk 6 ⟨5531, 5547, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_168 :
    b5art5_00bbb_evBoxOk 6 ⟨5547, 5563, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_169 :
    b5art5_00bbb_evBoxOk 6 ⟨5563, 5579, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_170 :
    b5art5_00bbb_evBoxOk 6 ⟨5579, 5595, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_171 :
    b5art5_00bbb_evBoxOk 6 ⟨5595, 5627, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_172 :
    b5art5_00bbb_evBoxOk 6 ⟨5627, 5659, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_173 :
    b5art5_00bbb_evBoxOk 6 ⟨5659, 5691, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_174 :
    b5art5_00bbb_evBoxOk 6 ⟨5691, 5723, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_175 :
    b5art5_00bbb_evBoxOk 6 ⟨5723, 5755, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_176 :
    b5art5_00bbb_evBoxOk 6 ⟨5755, 5787, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_177 :
    b5art5_00bbb_evBoxOk 6 ⟨5787, 5819, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_178 :
    b5art5_00bbb_evBoxOk 6 ⟨5819, 5851, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_179 :
    b5art5_00bbb_evBoxOk 6 ⟨5851, 5883, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_180 :
    b5art5_00bbb_evBoxOk 6 ⟨5883, 5915, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_181 :
    b5art5_00bbb_evBoxOk 6 ⟨5915, 5947, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_182 :
    b5art5_00bbb_evBoxOk 6 ⟨5947, 5979, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_183 :
    b5art5_00bbb_evBoxOk 6 ⟨5979, 6011, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_184 :
    b5art5_00bbb_evBoxOk 6 ⟨6011, 6043, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_185 :
    b5art5_00bbb_evBoxOk 6 ⟨6043, 6075, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_186 :
    b5art5_00bbb_evBoxOk 6 ⟨6075, 6107, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_187 :
    b5art5_00bbb_evBoxOk 6 ⟨6107, 6139, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_188 :
    b5art5_00bbb_evBoxOk 6 ⟨6139, 6171, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_189 :
    b5art5_00bbb_evBoxOk 6 ⟨6171, 6203, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_190 :
    b5art5_00bbb_evBoxOk 6 ⟨6203, 6235, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_191 :
    b5art5_00bbb_evBoxOk 6 ⟨6235, 6267, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_192 :
    b5art5_00bbb_evBoxOk 6 ⟨6267, 6299, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_193 :
    b5art5_00bbb_evBoxOk 6 ⟨6299, 6331, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_194 :
    b5art5_00bbb_evBoxOk 6 ⟨6331, 6363, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_195 :
    b5art5_00bbb_evBoxOk 6 ⟨6363, 6395, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_196 :
    b5art5_00bbb_evBoxOk 6 ⟨6395, 6427, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_197 :
    b5art5_00bbb_evBoxOk 6 ⟨6427, 6459, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_198 :
    b5art5_00bbb_evBoxOk 6 ⟨6459, 6491, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_199 :
    b5art5_00bbb_evBoxOk 6 ⟨6491, 6523, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_200 :
    b5art5_00bbb_evBoxOk 6 ⟨6523, 6555, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_201 :
    b5art5_00bbb_evBoxOk 6 ⟨6555, 6587, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_202 :
    b5art5_00bbb_evBoxOk 6 ⟨6587, 6619, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_203 :
    b5art5_00bbb_evBoxOk 6 ⟨6619, 6651, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_204 :
    b5art5_00bbb_evBoxOk 6 ⟨6651, 6683, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_205 :
    b5art5_00bbb_evBoxOk 6 ⟨6683, 6715, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_206 :
    b5art5_00bbb_evBoxOk 6 ⟨6715, 6747, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_207 :
    b5art5_00bbb_evBoxOk 6 ⟨6747, 6779, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_208 :
    b5art5_00bbb_evBoxOk 6 ⟨6779, 6811, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_209 :
    b5art5_00bbb_evBoxOk 6 ⟨6811, 6843, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_210 :
    b5art5_00bbb_evBoxOk 6 ⟨6843, 6875, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_211 :
    b5art5_00bbb_evBoxOk 6 ⟨6875, 6907, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_212 :
    b5art5_00bbb_evBoxOk 6 ⟨6907, 6939, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_213 :
    b5art5_00bbb_evBoxOk 6 ⟨6939, 7003, 512, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_214 :
    b5art5_00bbb_evBoxOk 6 ⟨7003, 7067, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_215 :
    b5art5_00bbb_evBoxOk 6 ⟨7067, 7131, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_216 :
    b5art5_00bbb_evBoxOk 6 ⟨7131, 7195, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_217 :
    b5art5_00bbb_evBoxOk 6 ⟨7195, 7259, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_218 :
    b5art5_00bbb_evBoxOk 6 ⟨7259, 7323, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_219 :
    b5art5_00bbb_evBoxOk 6 ⟨7323, 7387, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_220 :
    b5art5_00bbb_evBoxOk 6 ⟨7387, 7451, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_221 :
    b5art5_00bbb_evBoxOk 6 ⟨7451, 7515, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_222 :
    b5art5_00bbb_evBoxOk 6 ⟨7515, 7579, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_223 :
    b5art5_00bbb_evBoxOk 6 ⟨7579, 7643, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_224 :
    b5art5_00bbb_evBoxOk 6 ⟨7643, 7707, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_225 :
    b5art5_00bbb_evBoxOk 6 ⟨7707, 7771, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_226 :
    b5art5_00bbb_evBoxOk 6 ⟨7771, 7835, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_227 :
    b5art5_00bbb_evBoxOk 6 ⟨7835, 7899, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_228 :
    b5art5_00bbb_evBoxOk 6 ⟨7899, 7963, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_229 :
    b5art5_00bbb_evBoxOk 6 ⟨7963, 8027, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_230 :
    b5art5_00bbb_evBoxOk 6 ⟨8027, 8091, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_231 :
    b5art5_00bbb_evBoxOk 6 ⟨8091, 8155, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_232 :
    b5art5_00bbb_evBoxOk 6 ⟨8155, 8219, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_233 :
    b5art5_00bbb_evBoxOk 6 ⟨8219, 8283, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_234 :
    b5art5_00bbb_evBoxOk 6 ⟨8283, 8347, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_235 :
    b5art5_00bbb_evBoxOk 6 ⟨8347, 8411, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_236 :
    b5art5_00bbb_evBoxOk 6 ⟨8411, 8475, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_237 :
    b5art5_00bbb_evBoxOk 6 ⟨8475, 8539, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_238 :
    b5art5_00bbb_evBoxOk 6 ⟨8539, 8603, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_239 :
    b5art5_00bbb_evBoxOk 6 ⟨8603, 8667, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_240 :
    b5art5_00bbb_evBoxOk 6 ⟨8667, 8795, 512, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_241 :
    b5art5_00bbb_evBoxOk 6 ⟨8795, 8923, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_242 :
    b5art5_00bbb_evBoxOk 6 ⟨8923, 9051, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_243 :
    b5art5_00bbb_evBoxOk 6 ⟨9051, 9179, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_244 :
    b5art5_00bbb_evBoxOk 6 ⟨9179, 9307, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_245 :
    b5art5_00bbb_evBoxOk 6 ⟨9307, 9435, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_246 :
    b5art5_00bbb_evBoxOk 6 ⟨9435, 9563, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_247 :
    b5art5_00bbb_evBoxOk 6 ⟨9563, 9691, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_248 :
    b5art5_00bbb_evBoxOk 6 ⟨9691, 9819, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_249 :
    b5art5_00bbb_evBoxOk 6 ⟨9819, 9947, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_250 :
    b5art5_00bbb_evBoxOk 6 ⟨9947, 10075, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_251 :
    b5art5_00bbb_evBoxOk 6 ⟨10075, 10203, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_252 :
    b5art5_00bbb_evBoxOk 6 ⟨10203, 10331, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_253 :
    b5art5_00bbb_evBoxOk 6 ⟨10331, 10459, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_254 :
    b5art5_00bbb_evBoxOk 6 ⟨10459, 10587, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_255 :
    b5art5_00bbb_evBoxOk 6 ⟨10587, 10715, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_256 :
    b5art5_00bbb_evBoxOk 6 ⟨10715, 10843, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_257 :
    b5art5_00bbb_evBoxOk 6 ⟨10843, 10971, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_258 :
    b5art5_00bbb_evBoxOk 6 ⟨10971, 11099, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_259 :
    b5art5_00bbb_evBoxOk 6 ⟨11099, 11227, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_260 :
    b5art5_00bbb_evBoxOk 6 ⟨11227, 11355, 512, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_261 :
    b5art5_00bbb_evBoxOk 6 ⟨11355, 11611, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_262 :
    b5art5_00bbb_evBoxOk 6 ⟨11611, 11867, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_263 :
    b5art5_00bbb_evBoxOk 6 ⟨11867, 12123, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_264 :
    b5art5_00bbb_evBoxOk 6 ⟨12123, 12379, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_265 :
    b5art5_00bbb_evBoxOk 6 ⟨12379, 12635, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_266 :
    b5art5_00bbb_evBoxOk 6 ⟨12635, 12891, 512, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_267 :
    b5art5_00bbb_evBoxOk 6 ⟨12891, 13147, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_268 :
    b5art5_00bbb_evBoxOk 6 ⟨13147, 13403, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_269 :
    b5art5_00bbb_evBoxOk 6 ⟨13403, 13659, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_270 :
    b5art5_00bbb_evBoxOk 6 ⟨13659, 13915, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_271 :
    b5art5_00bbb_evBoxOk 6 ⟨13915, 14171, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_272 :
    b5art5_00bbb_evBoxOk 6 ⟨14171, 14427, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_273 :
    b5art5_00bbb_evBoxOk 6 ⟨14427, 14683, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_274 :
    b5art5_00bbb_evBoxOk 6 ⟨14683, 14939, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_275 :
    b5art5_00bbb_evBoxOk 6 ⟨14939, 15195, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_276 :
    b5art5_00bbb_evBoxOk 6 ⟨15195, 15451, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_277 :
    b5art5_00bbb_evBoxOk 6 ⟨15451, 15707, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_278 :
    b5art5_00bbb_evBoxOk 6 ⟨15707, 15963, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_279 :
    b5art5_00bbb_evBoxOk 6 ⟨15963, 16219, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_280 :
    b5art5_00bbb_evBoxOk 6 ⟨16219, 16475, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_281 :
    b5art5_00bbb_evBoxOk 6 ⟨16475, 16731, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_282 :
    b5art5_00bbb_evBoxOk 6 ⟨16731, 17243, 512, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_283 :
    b5art5_00bbb_evBoxOk 6 ⟨17243, 17755, 512, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_284 :
    b5art5_00bbb_evBoxOk 6 ⟨17755, 18267, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_285 :
    b5art5_00bbb_evBoxOk 6 ⟨18267, 18779, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_286 :
    b5art5_00bbb_evBoxOk 6 ⟨18779, 19291, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_287 :
    b5art5_00bbb_evBoxOk 6 ⟨19291, 19803, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_288 :
    b5art5_00bbb_evBoxOk 6 ⟨19803, 20315, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_289 :
    b5art5_00bbb_evBoxOk 6 ⟨20315, 20827, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_290 :
    b5art5_00bbb_evBoxOk 6 ⟨20827, 21339, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_291 :
    b5art5_00bbb_evBoxOk 6 ⟨21339, 21851, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_292 :
    b5art5_00bbb_evBoxOk 6 ⟨21851, 22363, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_293 :
    b5art5_00bbb_evBoxOk 6 ⟨22363, 22875, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_294 :
    b5art5_00bbb_evBoxOk 6 ⟨22875, 23387, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_295 :
    b5art5_00bbb_evBoxOk 6 ⟨23387, 23899, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_296 :
    b5art5_00bbb_evBoxOk 6 ⟨23899, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1
      4427 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1
      7 1 (b5art5_00bbb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_59 <|
  hr
private theorem b5art5_00bbb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1
      5027 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1
      4427 512 (b5art5_00bbb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_119 <|
  hr
private theorem b5art5_00bbb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1
      5883 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1
      5027 512 (b5art5_00bbb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_179 <|
  hr
private theorem b5art5_00bbb_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1
      8667 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1
      5883 512 (b5art5_00bbb_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_239 <|
  hr
private theorem b5art5_00bbb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1
      8667 512 b5art5_00bbb_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_ev6_296 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5art5_00bbb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_m11 b5art5_00bbb_m12 b5art5_00bbb_m22
      b5art5_00bbb_m11Col b5art5_00bbb_m12Col b5art5_00bbb_m22Col
      b5art5_00bbb_hsI b5art5_00bbb_hσI b5art5_00bbb_heI
      6 48 1
      7 1 b5art5_00bbb_ev6_boxes = true :=
  b5art5_00bbb_ev6_ok_s0 <|
  b5art5_00bbb_ev6_ok_s1 <|
  b5art5_00bbb_ev6_ok_s2 <|
  b5art5_00bbb_ev6_ok_s3 <|
  b5art5_00bbb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
