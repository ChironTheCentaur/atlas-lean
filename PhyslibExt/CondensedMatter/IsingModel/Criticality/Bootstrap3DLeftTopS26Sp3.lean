/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS26Core

/-!
# Single Spin Chunk 3 for `[0.505325, 0.505550] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS26` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS26_sp8_0 :
    ltS26_boxOk 8 ⟨9216, 9217, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_1 :
    ltS26_boxOk 8 ⟨9217, 9218, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_2 :
    ltS26_boxOk 8 ⟨9218, 9219, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_3 :
    ltS26_boxOk 8 ⟨9219, 9220, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_4 :
    ltS26_boxOk 8 ⟨9220, 9221, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_5 :
    ltS26_boxOk 8 ⟨9221, 9222, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_6 :
    ltS26_boxOk 8 ⟨9222, 9223, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_7 :
    ltS26_boxOk 8 ⟨9223, 9224, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_8 :
    ltS26_boxOk 8 ⟨9224, 9225, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_9 :
    ltS26_boxOk 8 ⟨9225, 9226, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_10 :
    ltS26_boxOk 8 ⟨9226, 9227, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_11 :
    ltS26_boxOk 8 ⟨9227, 9228, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_12 :
    ltS26_boxOk 8 ⟨4614, 4615, 512, 26, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_13 :
    ltS26_boxOk 8 ⟨4615, 4616, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_14 :
    ltS26_boxOk 8 ⟨4616, 4617, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_15 :
    ltS26_boxOk 8 ⟨4617, 4618, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_16 :
    ltS26_boxOk 8 ⟨4618, 4619, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_17 :
    ltS26_boxOk 8 ⟨4619, 4620, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_18 :
    ltS26_boxOk 8 ⟨4620, 4621, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_19 :
    ltS26_boxOk 8 ⟨4621, 4622, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_20 :
    ltS26_boxOk 8 ⟨4622, 4623, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_21 :
    ltS26_boxOk 8 ⟨4623, 4625, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_22 :
    ltS26_boxOk 8 ⟨4625, 4627, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_23 :
    ltS26_boxOk 8 ⟨4627, 4629, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_24 :
    ltS26_boxOk 8 ⟨4629, 4631, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_25 :
    ltS26_boxOk 8 ⟨4631, 4633, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_26 :
    ltS26_boxOk 8 ⟨4633, 4635, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_27 :
    ltS26_boxOk 8 ⟨4635, 4637, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_28 :
    ltS26_boxOk 8 ⟨4637, 4639, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_29 :
    ltS26_boxOk 8 ⟨4639, 4641, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_30 :
    ltS26_boxOk 8 ⟨4641, 4643, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_31 :
    ltS26_boxOk 8 ⟨4643, 4645, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_32 :
    ltS26_boxOk 8 ⟨4645, 4647, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_33 :
    ltS26_boxOk 8 ⟨4647, 4651, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_34 :
    ltS26_boxOk 8 ⟨4651, 4655, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_35 :
    ltS26_boxOk 8 ⟨4655, 4659, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_36 :
    ltS26_boxOk 8 ⟨4659, 4663, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_37 :
    ltS26_boxOk 8 ⟨4663, 4667, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_38 :
    ltS26_boxOk 8 ⟨4667, 4671, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_39 :
    ltS26_boxOk 8 ⟨4671, 4675, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_40 :
    ltS26_boxOk 8 ⟨4675, 4679, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_41 :
    ltS26_boxOk 8 ⟨4679, 4683, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_42 :
    ltS26_boxOk 8 ⟨4683, 4687, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_43 :
    ltS26_boxOk 8 ⟨4687, 4691, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_44 :
    ltS26_boxOk 8 ⟨4691, 4695, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_45 :
    ltS26_boxOk 8 ⟨4695, 4699, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_46 :
    ltS26_boxOk 8 ⟨4699, 4703, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_47 :
    ltS26_boxOk 8 ⟨4703, 4707, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_48 :
    ltS26_boxOk 8 ⟨4707, 4711, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_49 :
    ltS26_boxOk 8 ⟨4711, 4715, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_50 :
    ltS26_boxOk 8 ⟨4715, 4719, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_51 :
    ltS26_boxOk 8 ⟨4719, 4723, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_52 :
    ltS26_boxOk 8 ⟨4723, 4727, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_53 :
    ltS26_boxOk 8 ⟨4727, 4731, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_54 :
    ltS26_boxOk 8 ⟨4731, 4739, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_55 :
    ltS26_boxOk 8 ⟨4739, 4747, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_56 :
    ltS26_boxOk 8 ⟨4747, 4755, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_57 :
    ltS26_boxOk 8 ⟨4755, 4763, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_58 :
    ltS26_boxOk 8 ⟨4763, 4771, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_59 :
    ltS26_boxOk 8 ⟨4771, 4779, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_60 :
    ltS26_boxOk 8 ⟨4779, 4787, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_61 :
    ltS26_boxOk 8 ⟨4787, 4795, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_62 :
    ltS26_boxOk 8 ⟨4795, 4803, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_63 :
    ltS26_boxOk 8 ⟨4803, 4811, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_64 :
    ltS26_boxOk 8 ⟨4811, 4819, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_65 :
    ltS26_boxOk 8 ⟨4819, 4827, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_66 :
    ltS26_boxOk 8 ⟨4827, 4835, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_67 :
    ltS26_boxOk 8 ⟨4835, 4843, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_68 :
    ltS26_boxOk 8 ⟨4843, 4851, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_69 :
    ltS26_boxOk 8 ⟨4851, 4859, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_70 :
    ltS26_boxOk 8 ⟨4859, 4867, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_71 :
    ltS26_boxOk 8 ⟨4867, 4875, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_72 :
    ltS26_boxOk 8 ⟨4875, 4883, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_73 :
    ltS26_boxOk 8 ⟨4883, 4891, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_74 :
    ltS26_boxOk 8 ⟨4891, 4899, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_75 :
    ltS26_boxOk 8 ⟨4899, 4907, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_76 :
    ltS26_boxOk 8 ⟨4907, 4915, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_77 :
    ltS26_boxOk 8 ⟨4915, 4923, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_78 :
    ltS26_boxOk 8 ⟨4923, 4931, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_79 :
    ltS26_boxOk 8 ⟨4931, 4939, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_80 :
    ltS26_boxOk 8 ⟨4939, 4947, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_81 :
    ltS26_boxOk 8 ⟨4947, 4955, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_82 :
    ltS26_boxOk 8 ⟨4955, 4963, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_83 :
    ltS26_boxOk 8 ⟨4963, 4971, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_84 :
    ltS26_boxOk 8 ⟨4971, 4979, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_85 :
    ltS26_boxOk 8 ⟨4979, 4987, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_86 :
    ltS26_boxOk 8 ⟨4987, 4995, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_87 :
    ltS26_boxOk 8 ⟨4995, 5003, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_88 :
    ltS26_boxOk 8 ⟨5003, 5011, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_89 :
    ltS26_boxOk 8 ⟨5011, 5019, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_90 :
    ltS26_boxOk 8 ⟨5019, 5027, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_91 :
    ltS26_boxOk 8 ⟨5027, 5035, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_92 :
    ltS26_boxOk 8 ⟨5035, 5043, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_93 :
    ltS26_boxOk 8 ⟨5043, 5051, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_94 :
    ltS26_boxOk 8 ⟨5051, 5059, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_95 :
    ltS26_boxOk 8 ⟨5059, 5067, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_96 :
    ltS26_boxOk 8 ⟨5067, 5075, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_97 :
    ltS26_boxOk 8 ⟨5075, 5083, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_98 :
    ltS26_boxOk 8 ⟨5083, 5091, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_99 :
    ltS26_boxOk 8 ⟨5091, 5099, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_100 :
    ltS26_boxOk 8 ⟨5099, 5107, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_101 :
    ltS26_boxOk 8 ⟨5107, 5115, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_102 :
    ltS26_boxOk 8 ⟨5115, 5123, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_103 :
    ltS26_boxOk 8 ⟨5123, 5131, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_104 :
    ltS26_boxOk 8 ⟨5131, 5139, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_105 :
    ltS26_boxOk 8 ⟨5139, 5147, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_106 :
    ltS26_boxOk 8 ⟨5147, 5155, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_107 :
    ltS26_boxOk 8 ⟨5155, 5163, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_108 :
    ltS26_boxOk 8 ⟨5163, 5171, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_109 :
    ltS26_boxOk 8 ⟨5171, 5179, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_110 :
    ltS26_boxOk 8 ⟨5179, 5187, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_111 :
    ltS26_boxOk 8 ⟨5187, 5195, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_112 :
    ltS26_boxOk 8 ⟨5195, 5203, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_113 :
    ltS26_boxOk 8 ⟨5203, 5211, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_114 :
    ltS26_boxOk 8 ⟨5211, 5219, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_115 :
    ltS26_boxOk 8 ⟨5219, 5227, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_116 :
    ltS26_boxOk 8 ⟨5227, 5235, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_117 :
    ltS26_boxOk 8 ⟨5235, 5243, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_118 :
    ltS26_boxOk 8 ⟨5243, 5251, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_119 :
    ltS26_boxOk 8 ⟨5251, 5259, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_120 :
    ltS26_boxOk 8 ⟨5259, 5267, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_121 :
    ltS26_boxOk 8 ⟨5267, 5275, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_122 :
    ltS26_boxOk 8 ⟨5275, 5283, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_123 :
    ltS26_boxOk 8 ⟨5283, 5291, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_124 :
    ltS26_boxOk 8 ⟨5291, 5299, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_125 :
    ltS26_boxOk 8 ⟨5299, 5307, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_126 :
    ltS26_boxOk 8 ⟨5307, 5315, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_127 :
    ltS26_boxOk 8 ⟨5315, 5323, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_128 :
    ltS26_boxOk 8 ⟨5323, 5331, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_129 :
    ltS26_boxOk 8 ⟨5331, 5339, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_130 :
    ltS26_boxOk 8 ⟨5339, 5347, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_131 :
    ltS26_boxOk 8 ⟨5347, 5355, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_132 :
    ltS26_boxOk 8 ⟨5355, 5363, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_133 :
    ltS26_boxOk 8 ⟨5363, 5371, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_134 :
    ltS26_boxOk 8 ⟨5371, 5379, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_135 :
    ltS26_boxOk 8 ⟨5379, 5387, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_136 :
    ltS26_boxOk 8 ⟨5387, 5395, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_137 :
    ltS26_boxOk 8 ⟨5395, 5403, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_138 :
    ltS26_boxOk 8 ⟨5403, 5411, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_139 :
    ltS26_boxOk 8 ⟨5411, 5419, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_140 :
    ltS26_boxOk 8 ⟨5419, 5427, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_141 :
    ltS26_boxOk 8 ⟨5427, 5435, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_142 :
    ltS26_boxOk 8 ⟨5435, 5443, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_143 :
    ltS26_boxOk 8 ⟨5443, 5447, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_144 :
    ltS26_boxOk 8 ⟨5447, 5451, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_145 :
    ltS26_boxOk 8 ⟨5451, 5455, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_146 :
    ltS26_boxOk 8 ⟨5455, 5459, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_147 :
    ltS26_boxOk 8 ⟨5459, 5463, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_148 :
    ltS26_boxOk 8 ⟨5463, 5467, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_149 :
    ltS26_boxOk 8 ⟨5467, 5471, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_150 :
    ltS26_boxOk 8 ⟨5471, 5475, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_151 :
    ltS26_boxOk 8 ⟨5475, 5479, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_152 :
    ltS26_boxOk 8 ⟨5479, 5483, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_153 :
    ltS26_boxOk 8 ⟨5483, 5487, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_154 :
    ltS26_boxOk 8 ⟨5487, 5491, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_155 :
    ltS26_boxOk 8 ⟨5491, 5495, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_156 :
    ltS26_boxOk 8 ⟨5495, 5499, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_157 :
    ltS26_boxOk 8 ⟨5499, 5503, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_158 :
    ltS26_boxOk 8 ⟨5503, 5507, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_159 :
    ltS26_boxOk 8 ⟨5507, 5511, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_160 :
    ltS26_boxOk 8 ⟨5511, 5515, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_161 :
    ltS26_boxOk 8 ⟨5515, 5519, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_162 :
    ltS26_boxOk 8 ⟨5519, 5523, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_163 :
    ltS26_boxOk 8 ⟨5523, 5527, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_164 :
    ltS26_boxOk 8 ⟨5527, 5531, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_165 :
    ltS26_boxOk 8 ⟨5531, 5535, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_166 :
    ltS26_boxOk 8 ⟨5535, 5539, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_167 :
    ltS26_boxOk 8 ⟨5539, 5543, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_168 :
    ltS26_boxOk 8 ⟨5543, 5547, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_169 :
    ltS26_boxOk 8 ⟨5547, 5551, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_170 :
    ltS26_boxOk 8 ⟨5551, 5555, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_171 :
    ltS26_boxOk 8 ⟨5555, 5559, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_172 :
    ltS26_boxOk 8 ⟨5559, 5563, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_173 :
    ltS26_boxOk 8 ⟨5563, 5567, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_174 :
    ltS26_boxOk 8 ⟨5567, 5571, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_175 :
    ltS26_boxOk 8 ⟨5571, 5573, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_176 :
    ltS26_boxOk 8 ⟨5573, 5575, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_177 :
    ltS26_boxOk 8 ⟨5575, 5577, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_178 :
    ltS26_boxOk 8 ⟨5577, 5579, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_179 :
    ltS26_boxOk 8 ⟨5579, 5581, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_180 :
    ltS26_boxOk 8 ⟨5581, 5583, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_181 :
    ltS26_boxOk 8 ⟨5583, 5585, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_182 :
    ltS26_boxOk 8 ⟨5585, 5587, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_183 :
    ltS26_boxOk 8 ⟨5587, 5589, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_184 :
    ltS26_boxOk 8 ⟨5589, 5591, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_185 :
    ltS26_boxOk 8 ⟨5591, 5593, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_186 :
    ltS26_boxOk 8 ⟨5593, 5595, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_187 :
    ltS26_boxOk 8 ⟨5595, 5597, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_188 :
    ltS26_boxOk 8 ⟨5597, 5599, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_189 :
    ltS26_boxOk 8 ⟨5599, 5601, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_190 :
    ltS26_boxOk 8 ⟨5601, 5603, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_191 :
    ltS26_boxOk 8 ⟨5603, 5605, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_192 :
    ltS26_boxOk 8 ⟨5605, 5607, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_193 :
    ltS26_boxOk 8 ⟨5607, 5609, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_194 :
    ltS26_boxOk 8 ⟨5609, 5611, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_195 :
    ltS26_boxOk 8 ⟨5611, 5613, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_196 :
    ltS26_boxOk 8 ⟨5613, 5615, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_197 :
    ltS26_boxOk 8 ⟨5615, 5617, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_198 :
    ltS26_boxOk 8 ⟨5617, 5619, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_199 :
    ltS26_boxOk 8 ⟨5619, 5621, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_200 :
    ltS26_boxOk 8 ⟨5621, 5623, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_201 :
    ltS26_boxOk 8 ⟨5623, 5625, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_202 :
    ltS26_boxOk 8 ⟨5625, 5627, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_203 :
    ltS26_boxOk 8 ⟨5627, 5629, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_204 :
    ltS26_boxOk 8 ⟨5629, 5631, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_205 :
    ltS26_boxOk 8 ⟨5631, 5633, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_206 :
    ltS26_boxOk 8 ⟨5633, 5635, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_207 :
    ltS26_boxOk 8 ⟨5635, 5637, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_208 :
    ltS26_boxOk 8 ⟨5637, 5639, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_209 :
    ltS26_boxOk 8 ⟨5639, 5641, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_210 :
    ltS26_boxOk 8 ⟨5641, 5643, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_211 :
    ltS26_boxOk 8 ⟨5643, 5645, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_212 :
    ltS26_boxOk 8 ⟨5645, 5647, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_213 :
    ltS26_boxOk 8 ⟨5647, 5649, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_214 :
    ltS26_boxOk 8 ⟨5649, 5651, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_215 :
    ltS26_boxOk 8 ⟨5651, 5653, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_216 :
    ltS26_boxOk 8 ⟨5653, 5657, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_217 :
    ltS26_boxOk 8 ⟨5657, 5661, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_218 :
    ltS26_boxOk 8 ⟨5661, 5665, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_219 :
    ltS26_boxOk 8 ⟨5665, 5669, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_220 :
    ltS26_boxOk 8 ⟨5669, 5673, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_221 :
    ltS26_boxOk 8 ⟨5673, 5677, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_222 :
    ltS26_boxOk 8 ⟨5677, 5681, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_223 :
    ltS26_boxOk 8 ⟨5681, 5685, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_224 :
    ltS26_boxOk 8 ⟨5685, 5689, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_225 :
    ltS26_boxOk 8 ⟨5689, 5693, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_226 :
    ltS26_boxOk 8 ⟨5693, 5697, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_227 :
    ltS26_boxOk 8 ⟨5697, 5701, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_228 :
    ltS26_boxOk 8 ⟨5701, 5705, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_229 :
    ltS26_boxOk 8 ⟨5705, 5709, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_230 :
    ltS26_boxOk 8 ⟨5709, 5713, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_231 :
    ltS26_boxOk 8 ⟨5713, 5717, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_232 :
    ltS26_boxOk 8 ⟨5717, 5721, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_233 :
    ltS26_boxOk 8 ⟨5721, 5725, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_234 :
    ltS26_boxOk 8 ⟨5725, 5729, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_235 :
    ltS26_boxOk 8 ⟨5729, 5733, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_236 :
    ltS26_boxOk 8 ⟨5733, 5737, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_237 :
    ltS26_boxOk 8 ⟨5737, 5741, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_238 :
    ltS26_boxOk 8 ⟨5741, 5745, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_239 :
    ltS26_boxOk 8 ⟨5745, 5749, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_240 :
    ltS26_boxOk 8 ⟨5749, 5753, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_241 :
    ltS26_boxOk 8 ⟨5753, 5761, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_242 :
    ltS26_boxOk 8 ⟨5761, 5769, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_243 :
    ltS26_boxOk 8 ⟨5769, 5777, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_244 :
    ltS26_boxOk 8 ⟨5777, 5785, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_245 :
    ltS26_boxOk 8 ⟨5785, 5793, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_246 :
    ltS26_boxOk 8 ⟨5793, 5801, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_247 :
    ltS26_boxOk 8 ⟨5801, 5809, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_248 :
    ltS26_boxOk 8 ⟨5809, 5817, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_249 :
    ltS26_boxOk 8 ⟨5817, 5825, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_250 :
    ltS26_boxOk 8 ⟨5825, 5833, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_251 :
    ltS26_boxOk 8 ⟨5833, 5841, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_252 :
    ltS26_boxOk 8 ⟨5841, 5849, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_253 :
    ltS26_boxOk 8 ⟨5849, 5857, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_254 :
    ltS26_boxOk 8 ⟨5857, 5865, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_255 :
    ltS26_boxOk 8 ⟨5865, 5873, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_256 :
    ltS26_boxOk 8 ⟨5873, 5881, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_257 :
    ltS26_boxOk 8 ⟨5881, 5889, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_258 :
    ltS26_boxOk 8 ⟨5889, 5897, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_259 :
    ltS26_boxOk 8 ⟨5897, 5905, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_260 :
    ltS26_boxOk 8 ⟨5905, 5913, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_261 :
    ltS26_boxOk 8 ⟨5913, 5921, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_262 :
    ltS26_boxOk 8 ⟨5921, 5929, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_263 :
    ltS26_boxOk 8 ⟨5929, 5937, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_264 :
    ltS26_boxOk 8 ⟨5937, 5945, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_265 :
    ltS26_boxOk 8 ⟨5945, 5953, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_266 :
    ltS26_boxOk 8 ⟨5953, 5961, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_267 :
    ltS26_boxOk 8 ⟨5961, 5969, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_268 :
    ltS26_boxOk 8 ⟨5969, 5977, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_269 :
    ltS26_boxOk 8 ⟨5977, 5985, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_270 :
    ltS26_boxOk 8 ⟨5985, 6001, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_271 :
    ltS26_boxOk 8 ⟨6001, 6017, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_272 :
    ltS26_boxOk 8 ⟨6017, 6033, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_273 :
    ltS26_boxOk 8 ⟨6033, 6049, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_274 :
    ltS26_boxOk 8 ⟨6049, 6065, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_275 :
    ltS26_boxOk 8 ⟨6065, 6081, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_276 :
    ltS26_boxOk 8 ⟨6081, 6097, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_277 :
    ltS26_boxOk 8 ⟨6097, 6113, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_278 :
    ltS26_boxOk 8 ⟨6113, 6129, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_279 :
    ltS26_boxOk 8 ⟨6129, 6145, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_280 :
    ltS26_boxOk 8 ⟨6145, 6161, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_281 :
    ltS26_boxOk 8 ⟨6161, 6177, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_282 :
    ltS26_boxOk 8 ⟨6177, 6193, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_283 :
    ltS26_boxOk 8 ⟨6193, 6209, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_284 :
    ltS26_boxOk 8 ⟨6209, 6225, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_285 :
    ltS26_boxOk 8 ⟨6225, 6241, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_286 :
    ltS26_boxOk 8 ⟨6241, 6257, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_287 :
    ltS26_boxOk 8 ⟨6257, 6273, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_288 :
    ltS26_boxOk 8 ⟨6273, 6289, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_289 :
    ltS26_boxOk 8 ⟨6289, 6305, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_290 :
    ltS26_boxOk 8 ⟨6305, 6321, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_291 :
    ltS26_boxOk 8 ⟨6321, 6337, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_292 :
    ltS26_boxOk 8 ⟨6337, 6353, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_293 :
    ltS26_boxOk 8 ⟨6353, 6369, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_294 :
    ltS26_boxOk 8 ⟨6369, 6385, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_295 :
    ltS26_boxOk 8 ⟨6385, 6401, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_296 :
    ltS26_boxOk 8 ⟨6401, 6417, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_297 :
    ltS26_boxOk 8 ⟨6417, 6433, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_298 :
    ltS26_boxOk 8 ⟨6433, 6449, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_299 :
    ltS26_boxOk 8 ⟨6449, 6465, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_300 :
    ltS26_boxOk 8 ⟨6465, 6481, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_301 :
    ltS26_boxOk 8 ⟨6481, 6497, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_302 :
    ltS26_boxOk 8 ⟨6497, 6513, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_303 :
    ltS26_boxOk 8 ⟨6513, 6545, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_304 :
    ltS26_boxOk 8 ⟨6545, 6577, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_305 :
    ltS26_boxOk 8 ⟨6577, 6609, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_306 :
    ltS26_boxOk 8 ⟨6609, 6641, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_307 :
    ltS26_boxOk 8 ⟨6641, 6673, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_308 :
    ltS26_boxOk 8 ⟨6673, 6705, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_309 :
    ltS26_boxOk 8 ⟨6705, 6737, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_310 :
    ltS26_boxOk 8 ⟨6737, 6769, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_311 :
    ltS26_boxOk 8 ⟨6769, 6801, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_312 :
    ltS26_boxOk 8 ⟨6801, 6833, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_313 :
    ltS26_boxOk 8 ⟨6833, 6865, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_314 :
    ltS26_boxOk 8 ⟨6865, 6897, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_315 :
    ltS26_boxOk 8 ⟨6897, 6929, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_316 :
    ltS26_boxOk 8 ⟨6929, 6961, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_317 :
    ltS26_boxOk 8 ⟨6961, 6993, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_318 :
    ltS26_boxOk 8 ⟨6993, 7025, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_319 :
    ltS26_boxOk 8 ⟨7025, 7057, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_320 :
    ltS26_boxOk 8 ⟨7057, 7089, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_321 :
    ltS26_boxOk 8 ⟨7089, 7121, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_322 :
    ltS26_boxOk 8 ⟨7121, 7153, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_323 :
    ltS26_boxOk 8 ⟨7153, 7185, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_324 :
    ltS26_boxOk 8 ⟨7185, 7217, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_325 :
    ltS26_boxOk 8 ⟨7217, 7249, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_326 :
    ltS26_boxOk 8 ⟨7249, 7281, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_327 :
    ltS26_boxOk 8 ⟨7281, 7313, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_328 :
    ltS26_boxOk 8 ⟨7313, 7345, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_329 :
    ltS26_boxOk 8 ⟨7345, 7377, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_330 :
    ltS26_boxOk 8 ⟨7377, 7409, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_331 :
    ltS26_boxOk 8 ⟨7409, 7441, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_332 :
    ltS26_boxOk 8 ⟨7441, 7473, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_333 :
    ltS26_boxOk 8 ⟨7473, 7505, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_334 :
    ltS26_boxOk 8 ⟨7505, 7537, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_335 :
    ltS26_boxOk 8 ⟨7537, 7569, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_336 :
    ltS26_boxOk 8 ⟨7569, 7633, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_337 :
    ltS26_boxOk 8 ⟨7633, 7697, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_338 :
    ltS26_boxOk 8 ⟨7697, 7761, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_339 :
    ltS26_boxOk 8 ⟨7761, 7825, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_340 :
    ltS26_boxOk 8 ⟨7825, 7889, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_341 :
    ltS26_boxOk 8 ⟨7889, 7953, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_342 :
    ltS26_boxOk 8 ⟨7953, 8017, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_343 :
    ltS26_boxOk 8 ⟨8017, 8081, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_344 :
    ltS26_boxOk 8 ⟨8081, 8145, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_345 :
    ltS26_boxOk 8 ⟨8145, 8209, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_346 :
    ltS26_boxOk 8 ⟨8209, 8273, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_347 :
    ltS26_boxOk 8 ⟨8273, 8337, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_348 :
    ltS26_boxOk 8 ⟨8337, 8401, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_349 :
    ltS26_boxOk 8 ⟨8401, 8465, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_350 :
    ltS26_boxOk 8 ⟨8465, 8529, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_351 :
    ltS26_boxOk 8 ⟨8529, 8593, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_352 :
    ltS26_boxOk 8 ⟨8593, 8657, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_353 :
    ltS26_boxOk 8 ⟨8657, 8721, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_354 :
    ltS26_boxOk 8 ⟨8721, 8785, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_355 :
    ltS26_boxOk 8 ⟨8785, 8849, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_356 :
    ltS26_boxOk 8 ⟨8849, 8913, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_357 :
    ltS26_boxOk 8 ⟨8913, 8977, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_358 :
    ltS26_boxOk 8 ⟨8977, 9041, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_359 :
    ltS26_boxOk 8 ⟨9041, 9105, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_360 :
    ltS26_boxOk 8 ⟨9105, 9169, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_361 :
    ltS26_boxOk 8 ⟨9169, 9233, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_362 :
    ltS26_boxOk 8 ⟨9233, 9297, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_363 :
    ltS26_boxOk 8 ⟨9297, 9361, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_364 :
    ltS26_boxOk 8 ⟨9361, 9489, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_365 :
    ltS26_boxOk 8 ⟨9489, 9617, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_366 :
    ltS26_boxOk 8 ⟨9617, 9745, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_367 :
    ltS26_boxOk 8 ⟨9745, 9873, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_368 :
    ltS26_boxOk 8 ⟨9873, 10001, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_369 :
    ltS26_boxOk 8 ⟨10001, 10129, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_370 :
    ltS26_boxOk 8 ⟨10129, 10257, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_371 :
    ltS26_boxOk 8 ⟨10257, 10385, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_372 :
    ltS26_boxOk 8 ⟨10385, 10513, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_373 :
    ltS26_boxOk 8 ⟨10513, 10641, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_374 :
    ltS26_boxOk 8 ⟨10641, 10769, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_375 :
    ltS26_boxOk 8 ⟨10769, 10897, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_376 :
    ltS26_boxOk 8 ⟨10897, 11025, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_377 :
    ltS26_boxOk 8 ⟨11025, 11153, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_378 :
    ltS26_boxOk 8 ⟨11153, 11281, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_379 :
    ltS26_boxOk 8 ⟨11281, 11409, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_380 :
    ltS26_boxOk 8 ⟨11409, 11537, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_381 :
    ltS26_boxOk 8 ⟨11537, 11665, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_382 :
    ltS26_boxOk 8 ⟨11665, 11793, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_383 :
    ltS26_boxOk 8 ⟨11793, 11921, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_384 :
    ltS26_boxOk 8 ⟨11921, 12049, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_385 :
    ltS26_boxOk 8 ⟨12049, 12177, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_386 :
    ltS26_boxOk 8 ⟨12177, 12305, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_387 :
    ltS26_boxOk 8 ⟨12305, 12561, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_388 :
    ltS26_boxOk 8 ⟨12561, 12817, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_389 :
    ltS26_boxOk 8 ⟨12817, 13073, 512, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_390 :
    ltS26_boxOk 8 ⟨13073, 13329, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_391 :
    ltS26_boxOk 8 ⟨13329, 13585, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_392 :
    ltS26_boxOk 8 ⟨13585, 13841, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_393 :
    ltS26_boxOk 8 ⟨13841, 14097, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_394 :
    ltS26_boxOk 8 ⟨14097, 14353, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_395 :
    ltS26_boxOk 8 ⟨14353, 14609, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_396 :
    ltS26_boxOk 8 ⟨14609, 14865, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_397 :
    ltS26_boxOk 8 ⟨14865, 15121, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_398 :
    ltS26_boxOk 8 ⟨15121, 15377, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_399 :
    ltS26_boxOk 8 ⟨15377, 15633, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_400 :
    ltS26_boxOk 8 ⟨15633, 15889, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_401 :
    ltS26_boxOk 8 ⟨15889, 16145, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_402 :
    ltS26_boxOk 8 ⟨16145, 16401, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_403 :
    ltS26_boxOk 8 ⟨16401, 16657, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_404 :
    ltS26_boxOk 8 ⟨16657, 16913, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_405 :
    ltS26_boxOk 8 ⟨16913, 17169, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_406 :
    ltS26_boxOk 8 ⟨17169, 17425, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_407 :
    ltS26_boxOk 8 ⟨17425, 17681, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_408 :
    ltS26_boxOk 8 ⟨17681, 18193, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_409 :
    ltS26_boxOk 8 ⟨18193, 18705, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_410 :
    ltS26_boxOk 8 ⟨18705, 19217, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_411 :
    ltS26_boxOk 8 ⟨19217, 19729, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_412 :
    ltS26_boxOk 8 ⟨19729, 20241, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_413 :
    ltS26_boxOk 8 ⟨20241, 20753, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_414 :
    ltS26_boxOk 8 ⟨20753, 21265, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_415 :
    ltS26_boxOk 8 ⟨21265, 21777, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_416 :
    ltS26_boxOk 8 ⟨21777, 22289, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_417 :
    ltS26_boxOk 8 ⟨22289, 22801, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_418 :
    ltS26_boxOk 8 ⟨22801, 23313, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_419 :
    ltS26_boxOk 8 ⟨23313, 23825, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_420 :
    ltS26_boxOk 8 ⟨23825, 24337, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_421 :
    ltS26_boxOk 8 ⟨24337, 24849, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_422 :
    ltS26_boxOk 8 ⟨24849, 25361, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_423 :
    ltS26_boxOk 8 ⟨25361, 25873, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_424 :
    ltS26_boxOk 8 ⟨25873, 26385, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_425 :
    ltS26_boxOk 8 ⟨26385, 26897, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_426 :
    ltS26_boxOk 8 ⟨26897, 27409, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_427 :
    ltS26_boxOk 8 ⟨27409, 27921, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_428 :
    ltS26_boxOk 8 ⟨27921, 28433, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_429 :
    ltS26_boxOk 8 ⟨28433, 29457, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_430 :
    ltS26_boxOk 8 ⟨58914, 60177, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_431 :
    ltS26_boxOk 8 ⟨60177, 61440, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS26_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      4779 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      9 1 (ltS26_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_59 <|
  hr
private theorem ltS26_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      5259 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      4779 512 (ltS26_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_119 <|
  hr
private theorem ltS26_sp8_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      5581 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      5259 512 (ltS26_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_179 <|
  hr
private theorem ltS26_sp8_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      5749 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      5581 512 (ltS26_sp8_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_239 <|
  hr
private theorem ltS26_sp8_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      6465 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      5749 512 (ltS26_sp8_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_299 <|
  hr
private theorem ltS26_sp8_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      9105 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      6465 512 (ltS26_sp8_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_359 <|
  hr
private theorem ltS26_sp8_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      23825 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      9105 512 (ltS26_sp8_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_419 <|
  hr
private theorem ltS26_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      23825 512 ltS26_sp8_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS26_sp8_431 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS26_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS26_m11 ltS26_m11Col ltS26_hsI
      8 60 1
      9 1 ltS26_sp8_boxes = true :=
  ltS26_sp8_ok_s0 <|
  ltS26_sp8_ok_s1 <|
  ltS26_sp8_ok_s2 <|
  ltS26_sp8_ok_s3 <|
  ltS26_sp8_ok_s4 <|
  ltS26_sp8_ok_s5 <|
  ltS26_sp8_ok_s6 <|
  ltS26_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
