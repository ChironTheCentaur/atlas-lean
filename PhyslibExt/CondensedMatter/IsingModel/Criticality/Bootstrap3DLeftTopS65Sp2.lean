/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS65Core

/-!
# Single Spin Chunk 2 for `[0.51650, 0.51680] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS65` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS65_sp6_0 :
    ltS65_boxOk 6 ⟨896, 897, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_1 :
    ltS65_boxOk 6 ⟨1794, 1795, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_2 :
    ltS65_boxOk 6 ⟨1795, 1796, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_3 :
    ltS65_boxOk 6 ⟨1796, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_4 :
    ltS65_boxOk 6 ⟨1797, 1798, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_5 :
    ltS65_boxOk 6 ⟨1798, 1799, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_6 :
    ltS65_boxOk 6 ⟨1799, 1800, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_7 :
    ltS65_boxOk 6 ⟨3600, 3601, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_8 :
    ltS65_boxOk 6 ⟨3601, 3602, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_9 :
    ltS65_boxOk 6 ⟨3602, 3603, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_10 :
    ltS65_boxOk 6 ⟨3603, 3604, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_11 :
    ltS65_boxOk 6 ⟨3604, 3605, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_12 :
    ltS65_boxOk 6 ⟨3605, 3606, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_13 :
    ltS65_boxOk 6 ⟨3606, 3607, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_14 :
    ltS65_boxOk 6 ⟨3607, 3609, 512, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_15 :
    ltS65_boxOk 6 ⟨3609, 3611, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_16 :
    ltS65_boxOk 6 ⟨3611, 3613, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_17 :
    ltS65_boxOk 6 ⟨3613, 3615, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_18 :
    ltS65_boxOk 6 ⟨3615, 3617, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_19 :
    ltS65_boxOk 6 ⟨3617, 3619, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_20 :
    ltS65_boxOk 6 ⟨3619, 3623, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_21 :
    ltS65_boxOk 6 ⟨3623, 3627, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_22 :
    ltS65_boxOk 6 ⟨3627, 3631, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_23 :
    ltS65_boxOk 6 ⟨3631, 3635, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_24 :
    ltS65_boxOk 6 ⟨3635, 3639, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_25 :
    ltS65_boxOk 6 ⟨3639, 3643, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_26 :
    ltS65_boxOk 6 ⟨3643, 3647, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_27 :
    ltS65_boxOk 6 ⟨3647, 3651, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_28 :
    ltS65_boxOk 6 ⟨3651, 3659, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_29 :
    ltS65_boxOk 6 ⟨3659, 3667, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_30 :
    ltS65_boxOk 6 ⟨3667, 3675, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_31 :
    ltS65_boxOk 6 ⟨3675, 3683, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_32 :
    ltS65_boxOk 6 ⟨3683, 3691, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_33 :
    ltS65_boxOk 6 ⟨3691, 3699, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_34 :
    ltS65_boxOk 6 ⟨3699, 3707, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_35 :
    ltS65_boxOk 6 ⟨3707, 3715, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_36 :
    ltS65_boxOk 6 ⟨3715, 3723, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_37 :
    ltS65_boxOk 6 ⟨3723, 3731, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_38 :
    ltS65_boxOk 6 ⟨3731, 3739, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_39 :
    ltS65_boxOk 6 ⟨3739, 3747, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_40 :
    ltS65_boxOk 6 ⟨3747, 3755, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_41 :
    ltS65_boxOk 6 ⟨3755, 3771, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_42 :
    ltS65_boxOk 6 ⟨3771, 3787, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_43 :
    ltS65_boxOk 6 ⟨3787, 3803, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_44 :
    ltS65_boxOk 6 ⟨3803, 3819, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_45 :
    ltS65_boxOk 6 ⟨3819, 3835, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_46 :
    ltS65_boxOk 6 ⟨3835, 3851, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_47 :
    ltS65_boxOk 6 ⟨3851, 3867, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_48 :
    ltS65_boxOk 6 ⟨3867, 3883, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_49 :
    ltS65_boxOk 6 ⟨3883, 3899, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_50 :
    ltS65_boxOk 6 ⟨3899, 3915, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_51 :
    ltS65_boxOk 6 ⟨3915, 3931, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_52 :
    ltS65_boxOk 6 ⟨3931, 3947, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_53 :
    ltS65_boxOk 6 ⟨3947, 3963, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_54 :
    ltS65_boxOk 6 ⟨3963, 3979, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_55 :
    ltS65_boxOk 6 ⟨3979, 3995, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_56 :
    ltS65_boxOk 6 ⟨3995, 4011, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_57 :
    ltS65_boxOk 6 ⟨4011, 4027, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_58 :
    ltS65_boxOk 6 ⟨4027, 4043, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_59 :
    ltS65_boxOk 6 ⟨4043, 4059, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_60 :
    ltS65_boxOk 6 ⟨4059, 4075, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_61 :
    ltS65_boxOk 6 ⟨4075, 4091, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_62 :
    ltS65_boxOk 6 ⟨4091, 4107, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_63 :
    ltS65_boxOk 6 ⟨4107, 4123, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_64 :
    ltS65_boxOk 6 ⟨4123, 4139, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_65 :
    ltS65_boxOk 6 ⟨4139, 4155, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_66 :
    ltS65_boxOk 6 ⟨4155, 4171, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_67 :
    ltS65_boxOk 6 ⟨4171, 4187, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_68 :
    ltS65_boxOk 6 ⟨4187, 4203, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_69 :
    ltS65_boxOk 6 ⟨4203, 4219, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_70 :
    ltS65_boxOk 6 ⟨4219, 4235, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_71 :
    ltS65_boxOk 6 ⟨4235, 4251, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_72 :
    ltS65_boxOk 6 ⟨4251, 4267, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_73 :
    ltS65_boxOk 6 ⟨4267, 4283, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_74 :
    ltS65_boxOk 6 ⟨4283, 4299, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_75 :
    ltS65_boxOk 6 ⟨4299, 4315, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_76 :
    ltS65_boxOk 6 ⟨4315, 4331, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_77 :
    ltS65_boxOk 6 ⟨4331, 4347, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_78 :
    ltS65_boxOk 6 ⟨4347, 4363, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_79 :
    ltS65_boxOk 6 ⟨4363, 4379, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_80 :
    ltS65_boxOk 6 ⟨4379, 4395, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_81 :
    ltS65_boxOk 6 ⟨4395, 4411, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_82 :
    ltS65_boxOk 6 ⟨4411, 4427, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_83 :
    ltS65_boxOk 6 ⟨4427, 4443, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_84 :
    ltS65_boxOk 6 ⟨4443, 4459, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_85 :
    ltS65_boxOk 6 ⟨4459, 4475, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_86 :
    ltS65_boxOk 6 ⟨4475, 4491, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_87 :
    ltS65_boxOk 6 ⟨4491, 4507, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_88 :
    ltS65_boxOk 6 ⟨4507, 4523, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_89 :
    ltS65_boxOk 6 ⟨4523, 4539, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_90 :
    ltS65_boxOk 6 ⟨4539, 4555, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_91 :
    ltS65_boxOk 6 ⟨4555, 4571, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_92 :
    ltS65_boxOk 6 ⟨4571, 4587, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_93 :
    ltS65_boxOk 6 ⟨4587, 4603, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_94 :
    ltS65_boxOk 6 ⟨4603, 4619, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_95 :
    ltS65_boxOk 6 ⟨4619, 4635, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_96 :
    ltS65_boxOk 6 ⟨4635, 4651, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_97 :
    ltS65_boxOk 6 ⟨4651, 4667, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_98 :
    ltS65_boxOk 6 ⟨4667, 4683, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_99 :
    ltS65_boxOk 6 ⟨4683, 4699, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_100 :
    ltS65_boxOk 6 ⟨4699, 4715, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_101 :
    ltS65_boxOk 6 ⟨4715, 4731, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_102 :
    ltS65_boxOk 6 ⟨4731, 4747, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_103 :
    ltS65_boxOk 6 ⟨4747, 4763, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_104 :
    ltS65_boxOk 6 ⟨4763, 4779, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_105 :
    ltS65_boxOk 6 ⟨4779, 4795, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_106 :
    ltS65_boxOk 6 ⟨4795, 4811, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_107 :
    ltS65_boxOk 6 ⟨4811, 4819, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_108 :
    ltS65_boxOk 6 ⟨4819, 4827, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_109 :
    ltS65_boxOk 6 ⟨4827, 4835, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_110 :
    ltS65_boxOk 6 ⟨4835, 4843, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_111 :
    ltS65_boxOk 6 ⟨4843, 4851, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_112 :
    ltS65_boxOk 6 ⟨4851, 4859, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_113 :
    ltS65_boxOk 6 ⟨4859, 4867, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_114 :
    ltS65_boxOk 6 ⟨4867, 4875, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_115 :
    ltS65_boxOk 6 ⟨4875, 4883, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_116 :
    ltS65_boxOk 6 ⟨4883, 4891, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_117 :
    ltS65_boxOk 6 ⟨4891, 4899, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_118 :
    ltS65_boxOk 6 ⟨4899, 4907, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_119 :
    ltS65_boxOk 6 ⟨4907, 4915, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_120 :
    ltS65_boxOk 6 ⟨4915, 4923, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_121 :
    ltS65_boxOk 6 ⟨4923, 4931, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_122 :
    ltS65_boxOk 6 ⟨4931, 4939, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_123 :
    ltS65_boxOk 6 ⟨4939, 4947, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_124 :
    ltS65_boxOk 6 ⟨4947, 4951, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_125 :
    ltS65_boxOk 6 ⟨4951, 4955, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_126 :
    ltS65_boxOk 6 ⟨4955, 4959, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_127 :
    ltS65_boxOk 6 ⟨4959, 4963, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_128 :
    ltS65_boxOk 6 ⟨4963, 4967, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_129 :
    ltS65_boxOk 6 ⟨4967, 4971, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_130 :
    ltS65_boxOk 6 ⟨4971, 4975, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_131 :
    ltS65_boxOk 6 ⟨4975, 4979, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_132 :
    ltS65_boxOk 6 ⟨4979, 4983, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_133 :
    ltS65_boxOk 6 ⟨4983, 4987, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_134 :
    ltS65_boxOk 6 ⟨4987, 4991, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_135 :
    ltS65_boxOk 6 ⟨4991, 4995, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_136 :
    ltS65_boxOk 6 ⟨4995, 4999, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_137 :
    ltS65_boxOk 6 ⟨4999, 5003, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_138 :
    ltS65_boxOk 6 ⟨5003, 5007, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_139 :
    ltS65_boxOk 6 ⟨5007, 5011, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_140 :
    ltS65_boxOk 6 ⟨5011, 5015, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_141 :
    ltS65_boxOk 6 ⟨5015, 5019, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_142 :
    ltS65_boxOk 6 ⟨5019, 5023, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_143 :
    ltS65_boxOk 6 ⟨5023, 5027, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_144 :
    ltS65_boxOk 6 ⟨5027, 5031, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_145 :
    ltS65_boxOk 6 ⟨5031, 5035, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_146 :
    ltS65_boxOk 6 ⟨5035, 5039, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_147 :
    ltS65_boxOk 6 ⟨5039, 5043, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_148 :
    ltS65_boxOk 6 ⟨5043, 5051, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_149 :
    ltS65_boxOk 6 ⟨5051, 5059, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_150 :
    ltS65_boxOk 6 ⟨5059, 5067, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_151 :
    ltS65_boxOk 6 ⟨5067, 5075, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_152 :
    ltS65_boxOk 6 ⟨5075, 5083, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_153 :
    ltS65_boxOk 6 ⟨5083, 5091, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_154 :
    ltS65_boxOk 6 ⟨5091, 5099, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_155 :
    ltS65_boxOk 6 ⟨5099, 5107, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_156 :
    ltS65_boxOk 6 ⟨5107, 5115, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_157 :
    ltS65_boxOk 6 ⟨5115, 5123, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_158 :
    ltS65_boxOk 6 ⟨5123, 5131, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_159 :
    ltS65_boxOk 6 ⟨5131, 5139, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_160 :
    ltS65_boxOk 6 ⟨5139, 5147, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_161 :
    ltS65_boxOk 6 ⟨5147, 5155, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_162 :
    ltS65_boxOk 6 ⟨5155, 5171, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_163 :
    ltS65_boxOk 6 ⟨5171, 5187, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_164 :
    ltS65_boxOk 6 ⟨5187, 5203, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_165 :
    ltS65_boxOk 6 ⟨5203, 5219, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_166 :
    ltS65_boxOk 6 ⟨5219, 5235, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_167 :
    ltS65_boxOk 6 ⟨5235, 5251, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_168 :
    ltS65_boxOk 6 ⟨5251, 5267, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_169 :
    ltS65_boxOk 6 ⟨5267, 5283, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_170 :
    ltS65_boxOk 6 ⟨5283, 5299, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_171 :
    ltS65_boxOk 6 ⟨5299, 5315, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_172 :
    ltS65_boxOk 6 ⟨5315, 5331, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_173 :
    ltS65_boxOk 6 ⟨5331, 5347, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_174 :
    ltS65_boxOk 6 ⟨5347, 5363, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_175 :
    ltS65_boxOk 6 ⟨5363, 5379, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_176 :
    ltS65_boxOk 6 ⟨5379, 5395, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_177 :
    ltS65_boxOk 6 ⟨5395, 5411, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_178 :
    ltS65_boxOk 6 ⟨5411, 5443, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_179 :
    ltS65_boxOk 6 ⟨5443, 5475, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_180 :
    ltS65_boxOk 6 ⟨5475, 5507, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_181 :
    ltS65_boxOk 6 ⟨5507, 5539, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_182 :
    ltS65_boxOk 6 ⟨5539, 5571, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_183 :
    ltS65_boxOk 6 ⟨5571, 5603, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_184 :
    ltS65_boxOk 6 ⟨5603, 5635, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_185 :
    ltS65_boxOk 6 ⟨5635, 5667, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_186 :
    ltS65_boxOk 6 ⟨5667, 5699, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_187 :
    ltS65_boxOk 6 ⟨5699, 5731, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_188 :
    ltS65_boxOk 6 ⟨5731, 5763, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_189 :
    ltS65_boxOk 6 ⟨5763, 5795, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_190 :
    ltS65_boxOk 6 ⟨5795, 5827, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_191 :
    ltS65_boxOk 6 ⟨5827, 5859, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_192 :
    ltS65_boxOk 6 ⟨5859, 5891, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_193 :
    ltS65_boxOk 6 ⟨5891, 5923, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_194 :
    ltS65_boxOk 6 ⟨5923, 5955, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_195 :
    ltS65_boxOk 6 ⟨5955, 6019, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_196 :
    ltS65_boxOk 6 ⟨6019, 6083, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_197 :
    ltS65_boxOk 6 ⟨6083, 6147, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_198 :
    ltS65_boxOk 6 ⟨6147, 6211, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_199 :
    ltS65_boxOk 6 ⟨6211, 6275, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_200 :
    ltS65_boxOk 6 ⟨6275, 6339, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_201 :
    ltS65_boxOk 6 ⟨6339, 6403, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_202 :
    ltS65_boxOk 6 ⟨6403, 6467, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_203 :
    ltS65_boxOk 6 ⟨6467, 6531, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_204 :
    ltS65_boxOk 6 ⟨6531, 6595, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_205 :
    ltS65_boxOk 6 ⟨6595, 6659, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_206 :
    ltS65_boxOk 6 ⟨6659, 6723, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_207 :
    ltS65_boxOk 6 ⟨6723, 6787, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_208 :
    ltS65_boxOk 6 ⟨6787, 6851, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_209 :
    ltS65_boxOk 6 ⟨6851, 6915, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_210 :
    ltS65_boxOk 6 ⟨6915, 6979, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_211 :
    ltS65_boxOk 6 ⟨6979, 7043, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_212 :
    ltS65_boxOk 6 ⟨7043, 7171, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_213 :
    ltS65_boxOk 6 ⟨7171, 7299, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_214 :
    ltS65_boxOk 6 ⟨7299, 7427, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_215 :
    ltS65_boxOk 6 ⟨7427, 7555, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_216 :
    ltS65_boxOk 6 ⟨7555, 7683, 512, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_217 :
    ltS65_boxOk 6 ⟨7683, 7811, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_218 :
    ltS65_boxOk 6 ⟨7811, 7939, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_219 :
    ltS65_boxOk 6 ⟨7939, 8067, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_220 :
    ltS65_boxOk 6 ⟨8067, 8195, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_221 :
    ltS65_boxOk 6 ⟨8195, 8323, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_222 :
    ltS65_boxOk 6 ⟨8323, 8451, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_223 :
    ltS65_boxOk 6 ⟨8451, 8579, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_224 :
    ltS65_boxOk 6 ⟨8579, 8707, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_225 :
    ltS65_boxOk 6 ⟨8707, 8835, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_226 :
    ltS65_boxOk 6 ⟨8835, 8963, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_227 :
    ltS65_boxOk 6 ⟨8963, 9091, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_228 :
    ltS65_boxOk 6 ⟨9091, 9347, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_229 :
    ltS65_boxOk 6 ⟨9347, 9603, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_230 :
    ltS65_boxOk 6 ⟨9603, 9859, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_231 :
    ltS65_boxOk 6 ⟨9859, 10115, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_232 :
    ltS65_boxOk 6 ⟨10115, 10371, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_233 :
    ltS65_boxOk 6 ⟨10371, 10627, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_234 :
    ltS65_boxOk 6 ⟨10627, 10883, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_235 :
    ltS65_boxOk 6 ⟨10883, 11139, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_236 :
    ltS65_boxOk 6 ⟨11139, 11395, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_237 :
    ltS65_boxOk 6 ⟨11395, 11651, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_238 :
    ltS65_boxOk 6 ⟨11651, 11907, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_239 :
    ltS65_boxOk 6 ⟨11907, 12163, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_240 :
    ltS65_boxOk 6 ⟨12163, 12419, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_241 :
    ltS65_boxOk 6 ⟨12419, 12675, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_242 :
    ltS65_boxOk 6 ⟨12675, 12931, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_243 :
    ltS65_boxOk 6 ⟨12931, 13443, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_244 :
    ltS65_boxOk 6 ⟨13443, 13955, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_245 :
    ltS65_boxOk 6 ⟨13955, 14467, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_246 :
    ltS65_boxOk 6 ⟨14467, 14979, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_247 :
    ltS65_boxOk 6 ⟨14979, 15491, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_248 :
    ltS65_boxOk 6 ⟨15491, 16003, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_249 :
    ltS65_boxOk 6 ⟨16003, 16515, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_250 :
    ltS65_boxOk 6 ⟨16515, 17027, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_251 :
    ltS65_boxOk 6 ⟨17027, 17539, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_252 :
    ltS65_boxOk 6 ⟨17539, 18051, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_253 :
    ltS65_boxOk 6 ⟨18051, 18563, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_254 :
    ltS65_boxOk 6 ⟨18563, 19075, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_255 :
    ltS65_boxOk 6 ⟨19075, 19587, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_256 :
    ltS65_boxOk 6 ⟨19587, 20099, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_257 :
    ltS65_boxOk 6 ⟨20099, 21123, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_258 :
    ltS65_boxOk 6 ⟨21123, 22147, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_259 :
    ltS65_boxOk 6 ⟨22147, 23171, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_260 :
    ltS65_boxOk 6 ⟨23171, 24195, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_261 :
    ltS65_boxOk 6 ⟨24195, 25219, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_262 :
    ltS65_boxOk 6 ⟨25219, 26243, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_263 :
    ltS65_boxOk 6 ⟨26243, 27267, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_264 :
    ltS65_boxOk 6 ⟨27267, 28291, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_265 :
    ltS65_boxOk 6 ⟨28291, 29315, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_266 :
    ltS65_boxOk 6 ⟨29315, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp6_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      6 60 1
      4059 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      6 60 1
      7 1 (ltS65_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_59 <|
  hr
private theorem ltS65_sp6_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      6 60 1
      4915 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      6 60 1
      4059 512 (ltS65_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_119 <|
  hr
private theorem ltS65_sp6_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      6 60 1
      5475 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      6 60 1
      4915 512 (ltS65_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_179 <|
  hr
private theorem ltS65_sp6_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      6 60 1
      12163 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      6 60 1
      5475 512 (ltS65_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_239 <|
  hr
private theorem ltS65_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      6 60 1
      12163 512 ltS65_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp6_266 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS65_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      6 60 1
      7 1 ltS65_sp6_boxes = true :=
  ltS65_sp6_ok_s0 <|
  ltS65_sp6_ok_s1 <|
  ltS65_sp6_ok_s2 <|
  ltS65_sp6_ok_s3 <|
  ltS65_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
