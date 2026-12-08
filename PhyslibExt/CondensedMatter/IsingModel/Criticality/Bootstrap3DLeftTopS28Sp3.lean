/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS28Core

/-!
# Single Spin Chunk 3 for `[0.505700, 0.505850] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS28` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS28_sp8_0 :
    ltS28_boxOk 8 ⟨9216, 9217, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_1 :
    ltS28_boxOk 8 ⟨9217, 9218, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_2 :
    ltS28_boxOk 8 ⟨9218, 9219, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_3 :
    ltS28_boxOk 8 ⟨9219, 9220, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_4 :
    ltS28_boxOk 8 ⟨9220, 9221, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_5 :
    ltS28_boxOk 8 ⟨9221, 9222, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_6 :
    ltS28_boxOk 8 ⟨9222, 9223, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_7 :
    ltS28_boxOk 8 ⟨9223, 9224, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_8 :
    ltS28_boxOk 8 ⟨9224, 9225, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_9 :
    ltS28_boxOk 8 ⟨9225, 9226, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_10 :
    ltS28_boxOk 8 ⟨9226, 9227, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_11 :
    ltS28_boxOk 8 ⟨9227, 9228, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_12 :
    ltS28_boxOk 8 ⟨9228, 9229, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_13 :
    ltS28_boxOk 8 ⟨9229, 9230, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_14 :
    ltS28_boxOk 8 ⟨4615, 4616, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_15 :
    ltS28_boxOk 8 ⟨4616, 4617, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_16 :
    ltS28_boxOk 8 ⟨4617, 4618, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_17 :
    ltS28_boxOk 8 ⟨4618, 4619, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_18 :
    ltS28_boxOk 8 ⟨4619, 4620, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_19 :
    ltS28_boxOk 8 ⟨4620, 4621, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_20 :
    ltS28_boxOk 8 ⟨4621, 4622, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_21 :
    ltS28_boxOk 8 ⟨4622, 4623, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_22 :
    ltS28_boxOk 8 ⟨4623, 4625, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_23 :
    ltS28_boxOk 8 ⟨4625, 4627, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_24 :
    ltS28_boxOk 8 ⟨4627, 4629, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_25 :
    ltS28_boxOk 8 ⟨4629, 4631, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_26 :
    ltS28_boxOk 8 ⟨4631, 4633, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_27 :
    ltS28_boxOk 8 ⟨4633, 4635, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_28 :
    ltS28_boxOk 8 ⟨4635, 4637, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_29 :
    ltS28_boxOk 8 ⟨4637, 4639, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_30 :
    ltS28_boxOk 8 ⟨4639, 4641, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_31 :
    ltS28_boxOk 8 ⟨4641, 4643, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_32 :
    ltS28_boxOk 8 ⟨4643, 4645, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_33 :
    ltS28_boxOk 8 ⟨4645, 4647, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_34 :
    ltS28_boxOk 8 ⟨4647, 4651, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_35 :
    ltS28_boxOk 8 ⟨4651, 4655, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_36 :
    ltS28_boxOk 8 ⟨4655, 4659, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_37 :
    ltS28_boxOk 8 ⟨4659, 4663, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_38 :
    ltS28_boxOk 8 ⟨4663, 4667, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_39 :
    ltS28_boxOk 8 ⟨4667, 4671, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_40 :
    ltS28_boxOk 8 ⟨4671, 4675, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_41 :
    ltS28_boxOk 8 ⟨4675, 4679, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_42 :
    ltS28_boxOk 8 ⟨4679, 4683, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_43 :
    ltS28_boxOk 8 ⟨4683, 4687, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_44 :
    ltS28_boxOk 8 ⟨4687, 4691, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_45 :
    ltS28_boxOk 8 ⟨4691, 4695, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_46 :
    ltS28_boxOk 8 ⟨4695, 4699, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_47 :
    ltS28_boxOk 8 ⟨4699, 4703, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_48 :
    ltS28_boxOk 8 ⟨4703, 4707, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_49 :
    ltS28_boxOk 8 ⟨4707, 4711, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_50 :
    ltS28_boxOk 8 ⟨4711, 4715, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_51 :
    ltS28_boxOk 8 ⟨4715, 4719, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_52 :
    ltS28_boxOk 8 ⟨4719, 4723, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_53 :
    ltS28_boxOk 8 ⟨4723, 4727, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_54 :
    ltS28_boxOk 8 ⟨4727, 4731, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_55 :
    ltS28_boxOk 8 ⟨4731, 4739, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_56 :
    ltS28_boxOk 8 ⟨4739, 4747, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_57 :
    ltS28_boxOk 8 ⟨4747, 4755, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_58 :
    ltS28_boxOk 8 ⟨4755, 4763, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_59 :
    ltS28_boxOk 8 ⟨4763, 4771, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_60 :
    ltS28_boxOk 8 ⟨4771, 4779, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_61 :
    ltS28_boxOk 8 ⟨4779, 4787, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_62 :
    ltS28_boxOk 8 ⟨4787, 4795, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_63 :
    ltS28_boxOk 8 ⟨4795, 4803, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_64 :
    ltS28_boxOk 8 ⟨4803, 4811, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_65 :
    ltS28_boxOk 8 ⟨4811, 4819, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_66 :
    ltS28_boxOk 8 ⟨4819, 4827, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_67 :
    ltS28_boxOk 8 ⟨4827, 4835, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_68 :
    ltS28_boxOk 8 ⟨4835, 4843, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_69 :
    ltS28_boxOk 8 ⟨4843, 4851, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_70 :
    ltS28_boxOk 8 ⟨4851, 4859, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_71 :
    ltS28_boxOk 8 ⟨4859, 4867, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_72 :
    ltS28_boxOk 8 ⟨4867, 4875, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_73 :
    ltS28_boxOk 8 ⟨4875, 4883, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_74 :
    ltS28_boxOk 8 ⟨4883, 4891, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_75 :
    ltS28_boxOk 8 ⟨4891, 4899, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_76 :
    ltS28_boxOk 8 ⟨4899, 4907, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_77 :
    ltS28_boxOk 8 ⟨4907, 4915, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_78 :
    ltS28_boxOk 8 ⟨4915, 4923, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_79 :
    ltS28_boxOk 8 ⟨4923, 4931, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_80 :
    ltS28_boxOk 8 ⟨4931, 4939, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_81 :
    ltS28_boxOk 8 ⟨4939, 4947, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_82 :
    ltS28_boxOk 8 ⟨4947, 4955, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_83 :
    ltS28_boxOk 8 ⟨4955, 4963, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_84 :
    ltS28_boxOk 8 ⟨4963, 4971, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_85 :
    ltS28_boxOk 8 ⟨4971, 4979, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_86 :
    ltS28_boxOk 8 ⟨4979, 4987, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_87 :
    ltS28_boxOk 8 ⟨4987, 4995, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_88 :
    ltS28_boxOk 8 ⟨4995, 5003, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_89 :
    ltS28_boxOk 8 ⟨5003, 5011, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_90 :
    ltS28_boxOk 8 ⟨5011, 5019, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_91 :
    ltS28_boxOk 8 ⟨5019, 5027, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_92 :
    ltS28_boxOk 8 ⟨5027, 5035, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_93 :
    ltS28_boxOk 8 ⟨5035, 5043, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_94 :
    ltS28_boxOk 8 ⟨5043, 5051, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_95 :
    ltS28_boxOk 8 ⟨5051, 5059, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_96 :
    ltS28_boxOk 8 ⟨5059, 5067, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_97 :
    ltS28_boxOk 8 ⟨5067, 5075, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_98 :
    ltS28_boxOk 8 ⟨5075, 5083, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_99 :
    ltS28_boxOk 8 ⟨5083, 5091, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_100 :
    ltS28_boxOk 8 ⟨5091, 5099, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_101 :
    ltS28_boxOk 8 ⟨5099, 5107, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_102 :
    ltS28_boxOk 8 ⟨5107, 5115, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_103 :
    ltS28_boxOk 8 ⟨5115, 5123, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_104 :
    ltS28_boxOk 8 ⟨5123, 5131, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_105 :
    ltS28_boxOk 8 ⟨5131, 5139, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_106 :
    ltS28_boxOk 8 ⟨5139, 5147, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_107 :
    ltS28_boxOk 8 ⟨5147, 5155, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_108 :
    ltS28_boxOk 8 ⟨5155, 5163, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_109 :
    ltS28_boxOk 8 ⟨5163, 5171, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_110 :
    ltS28_boxOk 8 ⟨5171, 5179, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_111 :
    ltS28_boxOk 8 ⟨5179, 5187, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_112 :
    ltS28_boxOk 8 ⟨5187, 5195, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_113 :
    ltS28_boxOk 8 ⟨5195, 5203, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_114 :
    ltS28_boxOk 8 ⟨5203, 5211, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_115 :
    ltS28_boxOk 8 ⟨5211, 5219, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_116 :
    ltS28_boxOk 8 ⟨5219, 5227, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_117 :
    ltS28_boxOk 8 ⟨5227, 5235, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_118 :
    ltS28_boxOk 8 ⟨5235, 5243, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_119 :
    ltS28_boxOk 8 ⟨5243, 5251, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_120 :
    ltS28_boxOk 8 ⟨5251, 5259, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_121 :
    ltS28_boxOk 8 ⟨5259, 5267, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_122 :
    ltS28_boxOk 8 ⟨5267, 5275, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_123 :
    ltS28_boxOk 8 ⟨5275, 5283, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_124 :
    ltS28_boxOk 8 ⟨5283, 5291, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_125 :
    ltS28_boxOk 8 ⟨5291, 5299, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_126 :
    ltS28_boxOk 8 ⟨5299, 5307, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_127 :
    ltS28_boxOk 8 ⟨5307, 5315, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_128 :
    ltS28_boxOk 8 ⟨5315, 5323, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_129 :
    ltS28_boxOk 8 ⟨5323, 5331, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_130 :
    ltS28_boxOk 8 ⟨5331, 5339, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_131 :
    ltS28_boxOk 8 ⟨5339, 5347, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_132 :
    ltS28_boxOk 8 ⟨5347, 5355, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_133 :
    ltS28_boxOk 8 ⟨5355, 5363, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_134 :
    ltS28_boxOk 8 ⟨5363, 5371, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_135 :
    ltS28_boxOk 8 ⟨5371, 5379, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_136 :
    ltS28_boxOk 8 ⟨5379, 5387, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_137 :
    ltS28_boxOk 8 ⟨5387, 5395, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_138 :
    ltS28_boxOk 8 ⟨5395, 5403, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_139 :
    ltS28_boxOk 8 ⟨5403, 5411, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_140 :
    ltS28_boxOk 8 ⟨5411, 5419, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_141 :
    ltS28_boxOk 8 ⟨5419, 5427, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_142 :
    ltS28_boxOk 8 ⟨5427, 5435, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_143 :
    ltS28_boxOk 8 ⟨5435, 5443, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_144 :
    ltS28_boxOk 8 ⟨5443, 5447, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_145 :
    ltS28_boxOk 8 ⟨5447, 5451, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_146 :
    ltS28_boxOk 8 ⟨5451, 5455, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_147 :
    ltS28_boxOk 8 ⟨5455, 5459, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_148 :
    ltS28_boxOk 8 ⟨5459, 5463, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_149 :
    ltS28_boxOk 8 ⟨5463, 5467, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_150 :
    ltS28_boxOk 8 ⟨5467, 5471, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_151 :
    ltS28_boxOk 8 ⟨5471, 5475, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_152 :
    ltS28_boxOk 8 ⟨5475, 5479, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_153 :
    ltS28_boxOk 8 ⟨5479, 5483, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_154 :
    ltS28_boxOk 8 ⟨5483, 5487, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_155 :
    ltS28_boxOk 8 ⟨5487, 5491, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_156 :
    ltS28_boxOk 8 ⟨5491, 5495, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_157 :
    ltS28_boxOk 8 ⟨5495, 5499, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_158 :
    ltS28_boxOk 8 ⟨5499, 5503, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_159 :
    ltS28_boxOk 8 ⟨5503, 5507, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_160 :
    ltS28_boxOk 8 ⟨5507, 5511, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_161 :
    ltS28_boxOk 8 ⟨5511, 5515, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_162 :
    ltS28_boxOk 8 ⟨5515, 5519, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_163 :
    ltS28_boxOk 8 ⟨5519, 5523, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_164 :
    ltS28_boxOk 8 ⟨5523, 5527, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_165 :
    ltS28_boxOk 8 ⟨5527, 5531, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_166 :
    ltS28_boxOk 8 ⟨5531, 5535, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_167 :
    ltS28_boxOk 8 ⟨5535, 5539, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_168 :
    ltS28_boxOk 8 ⟨5539, 5543, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_169 :
    ltS28_boxOk 8 ⟨5543, 5547, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_170 :
    ltS28_boxOk 8 ⟨5547, 5551, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_171 :
    ltS28_boxOk 8 ⟨5551, 5555, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_172 :
    ltS28_boxOk 8 ⟨5555, 5559, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_173 :
    ltS28_boxOk 8 ⟨5559, 5563, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_174 :
    ltS28_boxOk 8 ⟨5563, 5565, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_175 :
    ltS28_boxOk 8 ⟨5565, 5567, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_176 :
    ltS28_boxOk 8 ⟨5567, 5569, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_177 :
    ltS28_boxOk 8 ⟨5569, 5571, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_178 :
    ltS28_boxOk 8 ⟨5571, 5573, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_179 :
    ltS28_boxOk 8 ⟨5573, 5575, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_180 :
    ltS28_boxOk 8 ⟨5575, 5577, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_181 :
    ltS28_boxOk 8 ⟨5577, 5579, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_182 :
    ltS28_boxOk 8 ⟨5579, 5581, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_183 :
    ltS28_boxOk 8 ⟨5581, 5583, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_184 :
    ltS28_boxOk 8 ⟨5583, 5585, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_185 :
    ltS28_boxOk 8 ⟨5585, 5587, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_186 :
    ltS28_boxOk 8 ⟨5587, 5589, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_187 :
    ltS28_boxOk 8 ⟨5589, 5591, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_188 :
    ltS28_boxOk 8 ⟨5591, 5593, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_189 :
    ltS28_boxOk 8 ⟨5593, 5595, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_190 :
    ltS28_boxOk 8 ⟨5595, 5597, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_191 :
    ltS28_boxOk 8 ⟨5597, 5599, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_192 :
    ltS28_boxOk 8 ⟨5599, 5601, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_193 :
    ltS28_boxOk 8 ⟨5601, 5603, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_194 :
    ltS28_boxOk 8 ⟨5603, 5605, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_195 :
    ltS28_boxOk 8 ⟨5605, 5607, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_196 :
    ltS28_boxOk 8 ⟨5607, 5609, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_197 :
    ltS28_boxOk 8 ⟨5609, 5611, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_198 :
    ltS28_boxOk 8 ⟨5611, 5613, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_199 :
    ltS28_boxOk 8 ⟨5613, 5615, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_200 :
    ltS28_boxOk 8 ⟨5615, 5617, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_201 :
    ltS28_boxOk 8 ⟨5617, 5619, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_202 :
    ltS28_boxOk 8 ⟨5619, 5621, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_203 :
    ltS28_boxOk 8 ⟨5621, 5623, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_204 :
    ltS28_boxOk 8 ⟨5623, 5625, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_205 :
    ltS28_boxOk 8 ⟨5625, 5627, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_206 :
    ltS28_boxOk 8 ⟨5627, 5629, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_207 :
    ltS28_boxOk 8 ⟨5629, 5631, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_208 :
    ltS28_boxOk 8 ⟨5631, 5633, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_209 :
    ltS28_boxOk 8 ⟨5633, 5635, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_210 :
    ltS28_boxOk 8 ⟨5635, 5637, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_211 :
    ltS28_boxOk 8 ⟨5637, 5639, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_212 :
    ltS28_boxOk 8 ⟨5639, 5641, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_213 :
    ltS28_boxOk 8 ⟨5641, 5643, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_214 :
    ltS28_boxOk 8 ⟨5643, 5645, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_215 :
    ltS28_boxOk 8 ⟨5645, 5647, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_216 :
    ltS28_boxOk 8 ⟨5647, 5649, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_217 :
    ltS28_boxOk 8 ⟨5649, 5651, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_218 :
    ltS28_boxOk 8 ⟨5651, 5653, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_219 :
    ltS28_boxOk 8 ⟨5653, 5655, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_220 :
    ltS28_boxOk 8 ⟨5655, 5657, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_221 :
    ltS28_boxOk 8 ⟨5657, 5659, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_222 :
    ltS28_boxOk 8 ⟨5659, 5661, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_223 :
    ltS28_boxOk 8 ⟨5661, 5665, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_224 :
    ltS28_boxOk 8 ⟨5665, 5669, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_225 :
    ltS28_boxOk 8 ⟨5669, 5673, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_226 :
    ltS28_boxOk 8 ⟨5673, 5677, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_227 :
    ltS28_boxOk 8 ⟨5677, 5681, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_228 :
    ltS28_boxOk 8 ⟨5681, 5685, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_229 :
    ltS28_boxOk 8 ⟨5685, 5689, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_230 :
    ltS28_boxOk 8 ⟨5689, 5693, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_231 :
    ltS28_boxOk 8 ⟨5693, 5697, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_232 :
    ltS28_boxOk 8 ⟨5697, 5701, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_233 :
    ltS28_boxOk 8 ⟨5701, 5705, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_234 :
    ltS28_boxOk 8 ⟨5705, 5709, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_235 :
    ltS28_boxOk 8 ⟨5709, 5713, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_236 :
    ltS28_boxOk 8 ⟨5713, 5717, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_237 :
    ltS28_boxOk 8 ⟨5717, 5721, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_238 :
    ltS28_boxOk 8 ⟨5721, 5725, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_239 :
    ltS28_boxOk 8 ⟨5725, 5729, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_240 :
    ltS28_boxOk 8 ⟨5729, 5733, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_241 :
    ltS28_boxOk 8 ⟨5733, 5737, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_242 :
    ltS28_boxOk 8 ⟨5737, 5741, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_243 :
    ltS28_boxOk 8 ⟨5741, 5745, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_244 :
    ltS28_boxOk 8 ⟨5745, 5749, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_245 :
    ltS28_boxOk 8 ⟨5749, 5753, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_246 :
    ltS28_boxOk 8 ⟨5753, 5757, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_247 :
    ltS28_boxOk 8 ⟨5757, 5765, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_248 :
    ltS28_boxOk 8 ⟨5765, 5773, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_249 :
    ltS28_boxOk 8 ⟨5773, 5781, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_250 :
    ltS28_boxOk 8 ⟨5781, 5789, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_251 :
    ltS28_boxOk 8 ⟨5789, 5797, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_252 :
    ltS28_boxOk 8 ⟨5797, 5805, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_253 :
    ltS28_boxOk 8 ⟨5805, 5813, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_254 :
    ltS28_boxOk 8 ⟨5813, 5821, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_255 :
    ltS28_boxOk 8 ⟨5821, 5829, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_256 :
    ltS28_boxOk 8 ⟨5829, 5837, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_257 :
    ltS28_boxOk 8 ⟨5837, 5845, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_258 :
    ltS28_boxOk 8 ⟨5845, 5853, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_259 :
    ltS28_boxOk 8 ⟨5853, 5861, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_260 :
    ltS28_boxOk 8 ⟨5861, 5869, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_261 :
    ltS28_boxOk 8 ⟨5869, 5877, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_262 :
    ltS28_boxOk 8 ⟨5877, 5885, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_263 :
    ltS28_boxOk 8 ⟨5885, 5893, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_264 :
    ltS28_boxOk 8 ⟨5893, 5901, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_265 :
    ltS28_boxOk 8 ⟨5901, 5909, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_266 :
    ltS28_boxOk 8 ⟨5909, 5917, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_267 :
    ltS28_boxOk 8 ⟨5917, 5925, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_268 :
    ltS28_boxOk 8 ⟨5925, 5933, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_269 :
    ltS28_boxOk 8 ⟨5933, 5941, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_270 :
    ltS28_boxOk 8 ⟨5941, 5949, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_271 :
    ltS28_boxOk 8 ⟨5949, 5957, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_272 :
    ltS28_boxOk 8 ⟨5957, 5965, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_273 :
    ltS28_boxOk 8 ⟨5965, 5973, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_274 :
    ltS28_boxOk 8 ⟨5973, 5981, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_275 :
    ltS28_boxOk 8 ⟨5981, 5997, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_276 :
    ltS28_boxOk 8 ⟨5997, 6013, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_277 :
    ltS28_boxOk 8 ⟨6013, 6029, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_278 :
    ltS28_boxOk 8 ⟨6029, 6045, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_279 :
    ltS28_boxOk 8 ⟨6045, 6061, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_280 :
    ltS28_boxOk 8 ⟨6061, 6077, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_281 :
    ltS28_boxOk 8 ⟨6077, 6093, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_282 :
    ltS28_boxOk 8 ⟨6093, 6109, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_283 :
    ltS28_boxOk 8 ⟨6109, 6125, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_284 :
    ltS28_boxOk 8 ⟨6125, 6141, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_285 :
    ltS28_boxOk 8 ⟨6141, 6157, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_286 :
    ltS28_boxOk 8 ⟨6157, 6173, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_287 :
    ltS28_boxOk 8 ⟨6173, 6189, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_288 :
    ltS28_boxOk 8 ⟨6189, 6205, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_289 :
    ltS28_boxOk 8 ⟨6205, 6221, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_290 :
    ltS28_boxOk 8 ⟨6221, 6237, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_291 :
    ltS28_boxOk 8 ⟨6237, 6253, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_292 :
    ltS28_boxOk 8 ⟨6253, 6269, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_293 :
    ltS28_boxOk 8 ⟨6269, 6285, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_294 :
    ltS28_boxOk 8 ⟨6285, 6301, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_295 :
    ltS28_boxOk 8 ⟨6301, 6317, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_296 :
    ltS28_boxOk 8 ⟨6317, 6333, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_297 :
    ltS28_boxOk 8 ⟨6333, 6349, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_298 :
    ltS28_boxOk 8 ⟨6349, 6365, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_299 :
    ltS28_boxOk 8 ⟨6365, 6381, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_300 :
    ltS28_boxOk 8 ⟨6381, 6397, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_301 :
    ltS28_boxOk 8 ⟨6397, 6413, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_302 :
    ltS28_boxOk 8 ⟨6413, 6429, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_303 :
    ltS28_boxOk 8 ⟨6429, 6445, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_304 :
    ltS28_boxOk 8 ⟨6445, 6461, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_305 :
    ltS28_boxOk 8 ⟨6461, 6477, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_306 :
    ltS28_boxOk 8 ⟨6477, 6493, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_307 :
    ltS28_boxOk 8 ⟨6493, 6509, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_308 :
    ltS28_boxOk 8 ⟨6509, 6541, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_309 :
    ltS28_boxOk 8 ⟨6541, 6573, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_310 :
    ltS28_boxOk 8 ⟨6573, 6605, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_311 :
    ltS28_boxOk 8 ⟨6605, 6637, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_312 :
    ltS28_boxOk 8 ⟨6637, 6669, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_313 :
    ltS28_boxOk 8 ⟨6669, 6701, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_314 :
    ltS28_boxOk 8 ⟨6701, 6733, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_315 :
    ltS28_boxOk 8 ⟨6733, 6765, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_316 :
    ltS28_boxOk 8 ⟨6765, 6797, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_317 :
    ltS28_boxOk 8 ⟨6797, 6829, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_318 :
    ltS28_boxOk 8 ⟨6829, 6861, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_319 :
    ltS28_boxOk 8 ⟨6861, 6893, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_320 :
    ltS28_boxOk 8 ⟨6893, 6925, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_321 :
    ltS28_boxOk 8 ⟨6925, 6957, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_322 :
    ltS28_boxOk 8 ⟨6957, 6989, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_323 :
    ltS28_boxOk 8 ⟨6989, 7021, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_324 :
    ltS28_boxOk 8 ⟨7021, 7053, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_325 :
    ltS28_boxOk 8 ⟨7053, 7085, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_326 :
    ltS28_boxOk 8 ⟨7085, 7117, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_327 :
    ltS28_boxOk 8 ⟨7117, 7149, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_328 :
    ltS28_boxOk 8 ⟨7149, 7181, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_329 :
    ltS28_boxOk 8 ⟨7181, 7213, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_330 :
    ltS28_boxOk 8 ⟨7213, 7245, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_331 :
    ltS28_boxOk 8 ⟨7245, 7277, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_332 :
    ltS28_boxOk 8 ⟨7277, 7309, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_333 :
    ltS28_boxOk 8 ⟨7309, 7341, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_334 :
    ltS28_boxOk 8 ⟨7341, 7373, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_335 :
    ltS28_boxOk 8 ⟨7373, 7405, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_336 :
    ltS28_boxOk 8 ⟨7405, 7437, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_337 :
    ltS28_boxOk 8 ⟨7437, 7469, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_338 :
    ltS28_boxOk 8 ⟨7469, 7501, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_339 :
    ltS28_boxOk 8 ⟨7501, 7533, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_340 :
    ltS28_boxOk 8 ⟨7533, 7565, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_341 :
    ltS28_boxOk 8 ⟨7565, 7629, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_342 :
    ltS28_boxOk 8 ⟨7629, 7693, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_343 :
    ltS28_boxOk 8 ⟨7693, 7757, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_344 :
    ltS28_boxOk 8 ⟨7757, 7821, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_345 :
    ltS28_boxOk 8 ⟨7821, 7885, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_346 :
    ltS28_boxOk 8 ⟨7885, 7949, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_347 :
    ltS28_boxOk 8 ⟨7949, 8013, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_348 :
    ltS28_boxOk 8 ⟨8013, 8077, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_349 :
    ltS28_boxOk 8 ⟨8077, 8141, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_350 :
    ltS28_boxOk 8 ⟨8141, 8205, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_351 :
    ltS28_boxOk 8 ⟨8205, 8269, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_352 :
    ltS28_boxOk 8 ⟨8269, 8333, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_353 :
    ltS28_boxOk 8 ⟨8333, 8397, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_354 :
    ltS28_boxOk 8 ⟨8397, 8461, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_355 :
    ltS28_boxOk 8 ⟨8461, 8525, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_356 :
    ltS28_boxOk 8 ⟨8525, 8589, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_357 :
    ltS28_boxOk 8 ⟨8589, 8653, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_358 :
    ltS28_boxOk 8 ⟨8653, 8717, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_359 :
    ltS28_boxOk 8 ⟨8717, 8781, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_360 :
    ltS28_boxOk 8 ⟨8781, 8845, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_361 :
    ltS28_boxOk 8 ⟨8845, 8909, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_362 :
    ltS28_boxOk 8 ⟨8909, 8973, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_363 :
    ltS28_boxOk 8 ⟨8973, 9037, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_364 :
    ltS28_boxOk 8 ⟨9037, 9101, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_365 :
    ltS28_boxOk 8 ⟨9101, 9165, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_366 :
    ltS28_boxOk 8 ⟨9165, 9229, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_367 :
    ltS28_boxOk 8 ⟨9229, 9293, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_368 :
    ltS28_boxOk 8 ⟨9293, 9357, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_369 :
    ltS28_boxOk 8 ⟨9357, 9485, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_370 :
    ltS28_boxOk 8 ⟨9485, 9613, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_371 :
    ltS28_boxOk 8 ⟨9613, 9741, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_372 :
    ltS28_boxOk 8 ⟨9741, 9869, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_373 :
    ltS28_boxOk 8 ⟨9869, 9997, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_374 :
    ltS28_boxOk 8 ⟨9997, 10125, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_375 :
    ltS28_boxOk 8 ⟨10125, 10253, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_376 :
    ltS28_boxOk 8 ⟨10253, 10381, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_377 :
    ltS28_boxOk 8 ⟨10381, 10509, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_378 :
    ltS28_boxOk 8 ⟨10509, 10637, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_379 :
    ltS28_boxOk 8 ⟨10637, 10765, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_380 :
    ltS28_boxOk 8 ⟨10765, 10893, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_381 :
    ltS28_boxOk 8 ⟨10893, 11021, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_382 :
    ltS28_boxOk 8 ⟨11021, 11149, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_383 :
    ltS28_boxOk 8 ⟨11149, 11277, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_384 :
    ltS28_boxOk 8 ⟨11277, 11405, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_385 :
    ltS28_boxOk 8 ⟨11405, 11533, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_386 :
    ltS28_boxOk 8 ⟨11533, 11661, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_387 :
    ltS28_boxOk 8 ⟨11661, 11789, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_388 :
    ltS28_boxOk 8 ⟨11789, 11917, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_389 :
    ltS28_boxOk 8 ⟨11917, 12045, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_390 :
    ltS28_boxOk 8 ⟨12045, 12173, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_391 :
    ltS28_boxOk 8 ⟨12173, 12301, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_392 :
    ltS28_boxOk 8 ⟨12301, 12557, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_393 :
    ltS28_boxOk 8 ⟨12557, 12813, 512, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_394 :
    ltS28_boxOk 8 ⟨12813, 13069, 512, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_395 :
    ltS28_boxOk 8 ⟨13069, 13325, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_396 :
    ltS28_boxOk 8 ⟨13325, 13581, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_397 :
    ltS28_boxOk 8 ⟨13581, 13837, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_398 :
    ltS28_boxOk 8 ⟨13837, 14093, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_399 :
    ltS28_boxOk 8 ⟨14093, 14349, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_400 :
    ltS28_boxOk 8 ⟨14349, 14605, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_401 :
    ltS28_boxOk 8 ⟨14605, 14861, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_402 :
    ltS28_boxOk 8 ⟨14861, 15117, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_403 :
    ltS28_boxOk 8 ⟨15117, 15373, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_404 :
    ltS28_boxOk 8 ⟨15373, 15629, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_405 :
    ltS28_boxOk 8 ⟨15629, 15885, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_406 :
    ltS28_boxOk 8 ⟨15885, 16141, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_407 :
    ltS28_boxOk 8 ⟨16141, 16397, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_408 :
    ltS28_boxOk 8 ⟨16397, 16653, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_409 :
    ltS28_boxOk 8 ⟨16653, 16909, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_410 :
    ltS28_boxOk 8 ⟨16909, 17165, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_411 :
    ltS28_boxOk 8 ⟨17165, 17421, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_412 :
    ltS28_boxOk 8 ⟨17421, 17677, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_413 :
    ltS28_boxOk 8 ⟨17677, 18189, 512, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_414 :
    ltS28_boxOk 8 ⟨18189, 18701, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_415 :
    ltS28_boxOk 8 ⟨18701, 19213, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_416 :
    ltS28_boxOk 8 ⟨19213, 19725, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_417 :
    ltS28_boxOk 8 ⟨19725, 20237, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_418 :
    ltS28_boxOk 8 ⟨20237, 20749, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_419 :
    ltS28_boxOk 8 ⟨20749, 21261, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_420 :
    ltS28_boxOk 8 ⟨21261, 21773, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_421 :
    ltS28_boxOk 8 ⟨21773, 22285, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_422 :
    ltS28_boxOk 8 ⟨22285, 22797, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_423 :
    ltS28_boxOk 8 ⟨22797, 23309, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_424 :
    ltS28_boxOk 8 ⟨23309, 23821, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_425 :
    ltS28_boxOk 8 ⟨23821, 24333, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_426 :
    ltS28_boxOk 8 ⟨24333, 24845, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_427 :
    ltS28_boxOk 8 ⟨24845, 25357, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_428 :
    ltS28_boxOk 8 ⟨25357, 25869, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_429 :
    ltS28_boxOk 8 ⟨25869, 26381, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_430 :
    ltS28_boxOk 8 ⟨26381, 26893, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_431 :
    ltS28_boxOk 8 ⟨26893, 27405, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_432 :
    ltS28_boxOk 8 ⟨27405, 27917, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_433 :
    ltS28_boxOk 8 ⟨27917, 28429, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_434 :
    ltS28_boxOk 8 ⟨28429, 29453, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_435 :
    ltS28_boxOk 8 ⟨58906, 60173, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_436 :
    ltS28_boxOk 8 ⟨60173, 61440, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      4771 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      9 1 (ltS28_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_59 <|
  hr
private theorem ltS28_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      5251 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      4771 512 (ltS28_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_119 <|
  hr
private theorem ltS28_sp8_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      5575 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      5251 512 (ltS28_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_179 <|
  hr
private theorem ltS28_sp8_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      5729 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      5575 512 (ltS28_sp8_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_239 <|
  hr
private theorem ltS28_sp8_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      6381 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      5729 512 (ltS28_sp8_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_299 <|
  hr
private theorem ltS28_sp8_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      8781 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      6381 512 (ltS28_sp8_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_359 <|
  hr
private theorem ltS28_sp8_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      21261 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      8781 512 (ltS28_sp8_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_419 <|
  hr
private theorem ltS28_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      21261 512 ltS28_sp8_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp8_436 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS28_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      8 60 1
      9 1 ltS28_sp8_boxes = true :=
  ltS28_sp8_ok_s0 <|
  ltS28_sp8_ok_s1 <|
  ltS28_sp8_ok_s2 <|
  ltS28_sp8_ok_s3 <|
  ltS28_sp8_ok_s4 <|
  ltS28_sp8_ok_s5 <|
  ltS28_sp8_ok_s6 <|
  ltS28_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
