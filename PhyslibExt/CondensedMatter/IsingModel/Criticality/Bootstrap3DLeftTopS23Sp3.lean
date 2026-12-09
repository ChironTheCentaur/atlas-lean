/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS23Core

/-!
# Single Spin Chunk 3 for `[0.5044, 0.5048] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS23` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS23_sp8_0 :
    ltS23_boxOk 8 ⟨4608, 4609, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_1 :
    ltS23_boxOk 8 ⟨4609, 4610, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_2 :
    ltS23_boxOk 8 ⟨4610, 4611, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_3 :
    ltS23_boxOk 8 ⟨4611, 4612, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_4 :
    ltS23_boxOk 8 ⟨4612, 4613, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_5 :
    ltS23_boxOk 8 ⟨4613, 4614, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_6 :
    ltS23_boxOk 8 ⟨4614, 4615, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_7 :
    ltS23_boxOk 8 ⟨4615, 4616, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_8 :
    ltS23_boxOk 8 ⟨4616, 4617, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_9 :
    ltS23_boxOk 8 ⟨4617, 4618, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_10 :
    ltS23_boxOk 8 ⟨4618, 4619, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_11 :
    ltS23_boxOk 8 ⟨4619, 4620, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_12 :
    ltS23_boxOk 8 ⟨4620, 4621, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_13 :
    ltS23_boxOk 8 ⟨4621, 4622, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_14 :
    ltS23_boxOk 8 ⟨4622, 4623, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_15 :
    ltS23_boxOk 8 ⟨4623, 4625, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_16 :
    ltS23_boxOk 8 ⟨4625, 4627, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_17 :
    ltS23_boxOk 8 ⟨4627, 4629, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_18 :
    ltS23_boxOk 8 ⟨4629, 4631, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_19 :
    ltS23_boxOk 8 ⟨4631, 4633, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_20 :
    ltS23_boxOk 8 ⟨4633, 4635, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_21 :
    ltS23_boxOk 8 ⟨4635, 4637, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_22 :
    ltS23_boxOk 8 ⟨4637, 4639, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_23 :
    ltS23_boxOk 8 ⟨4639, 4641, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_24 :
    ltS23_boxOk 8 ⟨4641, 4643, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_25 :
    ltS23_boxOk 8 ⟨4643, 4645, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_26 :
    ltS23_boxOk 8 ⟨4645, 4647, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_27 :
    ltS23_boxOk 8 ⟨4647, 4651, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_28 :
    ltS23_boxOk 8 ⟨4651, 4655, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_29 :
    ltS23_boxOk 8 ⟨4655, 4659, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_30 :
    ltS23_boxOk 8 ⟨4659, 4663, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_31 :
    ltS23_boxOk 8 ⟨4663, 4667, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_32 :
    ltS23_boxOk 8 ⟨4667, 4671, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_33 :
    ltS23_boxOk 8 ⟨4671, 4675, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_34 :
    ltS23_boxOk 8 ⟨4675, 4679, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_35 :
    ltS23_boxOk 8 ⟨4679, 4683, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_36 :
    ltS23_boxOk 8 ⟨4683, 4687, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_37 :
    ltS23_boxOk 8 ⟨4687, 4691, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_38 :
    ltS23_boxOk 8 ⟨4691, 4695, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_39 :
    ltS23_boxOk 8 ⟨4695, 4699, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_40 :
    ltS23_boxOk 8 ⟨4699, 4703, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_41 :
    ltS23_boxOk 8 ⟨4703, 4707, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_42 :
    ltS23_boxOk 8 ⟨4707, 4711, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_43 :
    ltS23_boxOk 8 ⟨4711, 4715, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_44 :
    ltS23_boxOk 8 ⟨4715, 4719, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_45 :
    ltS23_boxOk 8 ⟨4719, 4723, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_46 :
    ltS23_boxOk 8 ⟨4723, 4727, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_47 :
    ltS23_boxOk 8 ⟨4727, 4735, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_48 :
    ltS23_boxOk 8 ⟨4735, 4743, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_49 :
    ltS23_boxOk 8 ⟨4743, 4751, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_50 :
    ltS23_boxOk 8 ⟨4751, 4759, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_51 :
    ltS23_boxOk 8 ⟨4759, 4767, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_52 :
    ltS23_boxOk 8 ⟨4767, 4775, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_53 :
    ltS23_boxOk 8 ⟨4775, 4783, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_54 :
    ltS23_boxOk 8 ⟨4783, 4791, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_55 :
    ltS23_boxOk 8 ⟨4791, 4799, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_56 :
    ltS23_boxOk 8 ⟨4799, 4807, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_57 :
    ltS23_boxOk 8 ⟨4807, 4815, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_58 :
    ltS23_boxOk 8 ⟨4815, 4823, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_59 :
    ltS23_boxOk 8 ⟨4823, 4831, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_60 :
    ltS23_boxOk 8 ⟨4831, 4839, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_61 :
    ltS23_boxOk 8 ⟨4839, 4847, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_62 :
    ltS23_boxOk 8 ⟨4847, 4855, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_63 :
    ltS23_boxOk 8 ⟨4855, 4863, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_64 :
    ltS23_boxOk 8 ⟨4863, 4871, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_65 :
    ltS23_boxOk 8 ⟨4871, 4879, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_66 :
    ltS23_boxOk 8 ⟨4879, 4887, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_67 :
    ltS23_boxOk 8 ⟨4887, 4895, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_68 :
    ltS23_boxOk 8 ⟨4895, 4903, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_69 :
    ltS23_boxOk 8 ⟨4903, 4911, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_70 :
    ltS23_boxOk 8 ⟨4911, 4919, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_71 :
    ltS23_boxOk 8 ⟨4919, 4927, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_72 :
    ltS23_boxOk 8 ⟨4927, 4935, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_73 :
    ltS23_boxOk 8 ⟨4935, 4943, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_74 :
    ltS23_boxOk 8 ⟨4943, 4951, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_75 :
    ltS23_boxOk 8 ⟨4951, 4959, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_76 :
    ltS23_boxOk 8 ⟨4959, 4967, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_77 :
    ltS23_boxOk 8 ⟨4967, 4975, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_78 :
    ltS23_boxOk 8 ⟨4975, 4983, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_79 :
    ltS23_boxOk 8 ⟨4983, 4991, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_80 :
    ltS23_boxOk 8 ⟨4991, 4999, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_81 :
    ltS23_boxOk 8 ⟨4999, 5007, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_82 :
    ltS23_boxOk 8 ⟨5007, 5015, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_83 :
    ltS23_boxOk 8 ⟨5015, 5023, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_84 :
    ltS23_boxOk 8 ⟨5023, 5031, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_85 :
    ltS23_boxOk 8 ⟨5031, 5039, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_86 :
    ltS23_boxOk 8 ⟨5039, 5047, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_87 :
    ltS23_boxOk 8 ⟨5047, 5055, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_88 :
    ltS23_boxOk 8 ⟨5055, 5063, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_89 :
    ltS23_boxOk 8 ⟨5063, 5071, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_90 :
    ltS23_boxOk 8 ⟨5071, 5079, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_91 :
    ltS23_boxOk 8 ⟨5079, 5087, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_92 :
    ltS23_boxOk 8 ⟨5087, 5095, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_93 :
    ltS23_boxOk 8 ⟨5095, 5103, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_94 :
    ltS23_boxOk 8 ⟨5103, 5111, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_95 :
    ltS23_boxOk 8 ⟨5111, 5119, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_96 :
    ltS23_boxOk 8 ⟨5119, 5127, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_97 :
    ltS23_boxOk 8 ⟨5127, 5135, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_98 :
    ltS23_boxOk 8 ⟨5135, 5143, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_99 :
    ltS23_boxOk 8 ⟨5143, 5151, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_100 :
    ltS23_boxOk 8 ⟨5151, 5159, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_101 :
    ltS23_boxOk 8 ⟨5159, 5167, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_102 :
    ltS23_boxOk 8 ⟨5167, 5175, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_103 :
    ltS23_boxOk 8 ⟨5175, 5183, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_104 :
    ltS23_boxOk 8 ⟨5183, 5191, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_105 :
    ltS23_boxOk 8 ⟨5191, 5199, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_106 :
    ltS23_boxOk 8 ⟨5199, 5207, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_107 :
    ltS23_boxOk 8 ⟨5207, 5215, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_108 :
    ltS23_boxOk 8 ⟨5215, 5223, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_109 :
    ltS23_boxOk 8 ⟨5223, 5231, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_110 :
    ltS23_boxOk 8 ⟨5231, 5239, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_111 :
    ltS23_boxOk 8 ⟨5239, 5247, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_112 :
    ltS23_boxOk 8 ⟨5247, 5255, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_113 :
    ltS23_boxOk 8 ⟨5255, 5263, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_114 :
    ltS23_boxOk 8 ⟨5263, 5271, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_115 :
    ltS23_boxOk 8 ⟨5271, 5279, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_116 :
    ltS23_boxOk 8 ⟨5279, 5287, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_117 :
    ltS23_boxOk 8 ⟨5287, 5295, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_118 :
    ltS23_boxOk 8 ⟨5295, 5303, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_119 :
    ltS23_boxOk 8 ⟨5303, 5311, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_120 :
    ltS23_boxOk 8 ⟨5311, 5319, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_121 :
    ltS23_boxOk 8 ⟨5319, 5327, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_122 :
    ltS23_boxOk 8 ⟨5327, 5335, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_123 :
    ltS23_boxOk 8 ⟨5335, 5343, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_124 :
    ltS23_boxOk 8 ⟨5343, 5351, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_125 :
    ltS23_boxOk 8 ⟨5351, 5359, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_126 :
    ltS23_boxOk 8 ⟨5359, 5367, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_127 :
    ltS23_boxOk 8 ⟨5367, 5375, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_128 :
    ltS23_boxOk 8 ⟨5375, 5383, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_129 :
    ltS23_boxOk 8 ⟨5383, 5391, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_130 :
    ltS23_boxOk 8 ⟨5391, 5399, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_131 :
    ltS23_boxOk 8 ⟨5399, 5407, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_132 :
    ltS23_boxOk 8 ⟨5407, 5415, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_133 :
    ltS23_boxOk 8 ⟨5415, 5423, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_134 :
    ltS23_boxOk 8 ⟨5423, 5431, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_135 :
    ltS23_boxOk 8 ⟨5431, 5439, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_136 :
    ltS23_boxOk 8 ⟨5439, 5447, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_137 :
    ltS23_boxOk 8 ⟨5447, 5451, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_138 :
    ltS23_boxOk 8 ⟨5451, 5455, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_139 :
    ltS23_boxOk 8 ⟨5455, 5459, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_140 :
    ltS23_boxOk 8 ⟨5459, 5463, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_141 :
    ltS23_boxOk 8 ⟨5463, 5467, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_142 :
    ltS23_boxOk 8 ⟨5467, 5471, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_143 :
    ltS23_boxOk 8 ⟨5471, 5475, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_144 :
    ltS23_boxOk 8 ⟨5475, 5479, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_145 :
    ltS23_boxOk 8 ⟨5479, 5483, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_146 :
    ltS23_boxOk 8 ⟨5483, 5487, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_147 :
    ltS23_boxOk 8 ⟨5487, 5491, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_148 :
    ltS23_boxOk 8 ⟨5491, 5495, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_149 :
    ltS23_boxOk 8 ⟨5495, 5499, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_150 :
    ltS23_boxOk 8 ⟨5499, 5503, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_151 :
    ltS23_boxOk 8 ⟨5503, 5507, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_152 :
    ltS23_boxOk 8 ⟨5507, 5511, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_153 :
    ltS23_boxOk 8 ⟨5511, 5515, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_154 :
    ltS23_boxOk 8 ⟨5515, 5519, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_155 :
    ltS23_boxOk 8 ⟨5519, 5523, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_156 :
    ltS23_boxOk 8 ⟨5523, 5527, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_157 :
    ltS23_boxOk 8 ⟨5527, 5531, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_158 :
    ltS23_boxOk 8 ⟨5531, 5535, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_159 :
    ltS23_boxOk 8 ⟨5535, 5539, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_160 :
    ltS23_boxOk 8 ⟨5539, 5543, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_161 :
    ltS23_boxOk 8 ⟨5543, 5547, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_162 :
    ltS23_boxOk 8 ⟨5547, 5551, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_163 :
    ltS23_boxOk 8 ⟨5551, 5555, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_164 :
    ltS23_boxOk 8 ⟨5555, 5559, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_165 :
    ltS23_boxOk 8 ⟨5559, 5563, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_166 :
    ltS23_boxOk 8 ⟨5563, 5567, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_167 :
    ltS23_boxOk 8 ⟨5567, 5571, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_168 :
    ltS23_boxOk 8 ⟨5571, 5575, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_169 :
    ltS23_boxOk 8 ⟨5575, 5579, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_170 :
    ltS23_boxOk 8 ⟨5579, 5583, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_171 :
    ltS23_boxOk 8 ⟨5583, 5587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_172 :
    ltS23_boxOk 8 ⟨5587, 5591, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_173 :
    ltS23_boxOk 8 ⟨5591, 5595, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_174 :
    ltS23_boxOk 8 ⟨5595, 5599, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_175 :
    ltS23_boxOk 8 ⟨5599, 5603, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_176 :
    ltS23_boxOk 8 ⟨5603, 5607, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_177 :
    ltS23_boxOk 8 ⟨5607, 5611, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_178 :
    ltS23_boxOk 8 ⟨5611, 5615, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_179 :
    ltS23_boxOk 8 ⟨5615, 5619, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_180 :
    ltS23_boxOk 8 ⟨5619, 5623, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_181 :
    ltS23_boxOk 8 ⟨5623, 5627, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_182 :
    ltS23_boxOk 8 ⟨5627, 5631, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_183 :
    ltS23_boxOk 8 ⟨5631, 5635, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_184 :
    ltS23_boxOk 8 ⟨5635, 5639, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_185 :
    ltS23_boxOk 8 ⟨5639, 5643, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_186 :
    ltS23_boxOk 8 ⟨5643, 5647, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_187 :
    ltS23_boxOk 8 ⟨5647, 5651, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_188 :
    ltS23_boxOk 8 ⟨5651, 5655, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_189 :
    ltS23_boxOk 8 ⟨5655, 5659, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_190 :
    ltS23_boxOk 8 ⟨5659, 5663, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_191 :
    ltS23_boxOk 8 ⟨5663, 5667, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_192 :
    ltS23_boxOk 8 ⟨5667, 5671, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_193 :
    ltS23_boxOk 8 ⟨5671, 5675, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_194 :
    ltS23_boxOk 8 ⟨5675, 5679, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_195 :
    ltS23_boxOk 8 ⟨5679, 5683, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_196 :
    ltS23_boxOk 8 ⟨5683, 5687, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_197 :
    ltS23_boxOk 8 ⟨5687, 5691, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_198 :
    ltS23_boxOk 8 ⟨5691, 5695, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_199 :
    ltS23_boxOk 8 ⟨5695, 5699, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_200 :
    ltS23_boxOk 8 ⟨5699, 5703, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_201 :
    ltS23_boxOk 8 ⟨5703, 5707, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_202 :
    ltS23_boxOk 8 ⟨5707, 5711, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_203 :
    ltS23_boxOk 8 ⟨5711, 5715, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_204 :
    ltS23_boxOk 8 ⟨5715, 5719, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_205 :
    ltS23_boxOk 8 ⟨5719, 5723, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_206 :
    ltS23_boxOk 8 ⟨5723, 5727, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_207 :
    ltS23_boxOk 8 ⟨5727, 5731, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_208 :
    ltS23_boxOk 8 ⟨5731, 5735, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_209 :
    ltS23_boxOk 8 ⟨5735, 5739, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_210 :
    ltS23_boxOk 8 ⟨5739, 5743, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_211 :
    ltS23_boxOk 8 ⟨5743, 5747, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_212 :
    ltS23_boxOk 8 ⟨5747, 5755, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_213 :
    ltS23_boxOk 8 ⟨5755, 5763, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_214 :
    ltS23_boxOk 8 ⟨5763, 5771, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_215 :
    ltS23_boxOk 8 ⟨5771, 5779, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_216 :
    ltS23_boxOk 8 ⟨5779, 5787, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_217 :
    ltS23_boxOk 8 ⟨5787, 5795, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_218 :
    ltS23_boxOk 8 ⟨5795, 5803, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_219 :
    ltS23_boxOk 8 ⟨5803, 5811, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_220 :
    ltS23_boxOk 8 ⟨5811, 5819, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_221 :
    ltS23_boxOk 8 ⟨5819, 5827, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_222 :
    ltS23_boxOk 8 ⟨5827, 5835, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_223 :
    ltS23_boxOk 8 ⟨5835, 5843, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_224 :
    ltS23_boxOk 8 ⟨5843, 5851, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_225 :
    ltS23_boxOk 8 ⟨5851, 5859, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_226 :
    ltS23_boxOk 8 ⟨5859, 5867, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_227 :
    ltS23_boxOk 8 ⟨5867, 5875, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_228 :
    ltS23_boxOk 8 ⟨5875, 5883, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_229 :
    ltS23_boxOk 8 ⟨5883, 5891, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_230 :
    ltS23_boxOk 8 ⟨5891, 5899, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_231 :
    ltS23_boxOk 8 ⟨5899, 5907, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_232 :
    ltS23_boxOk 8 ⟨5907, 5915, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_233 :
    ltS23_boxOk 8 ⟨5915, 5923, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_234 :
    ltS23_boxOk 8 ⟨5923, 5931, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_235 :
    ltS23_boxOk 8 ⟨5931, 5939, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_236 :
    ltS23_boxOk 8 ⟨5939, 5947, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_237 :
    ltS23_boxOk 8 ⟨5947, 5955, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_238 :
    ltS23_boxOk 8 ⟨5955, 5963, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_239 :
    ltS23_boxOk 8 ⟨5963, 5971, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_240 :
    ltS23_boxOk 8 ⟨5971, 5979, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_241 :
    ltS23_boxOk 8 ⟨5979, 5995, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_242 :
    ltS23_boxOk 8 ⟨5995, 6011, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_243 :
    ltS23_boxOk 8 ⟨6011, 6027, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_244 :
    ltS23_boxOk 8 ⟨6027, 6043, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_245 :
    ltS23_boxOk 8 ⟨6043, 6059, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_246 :
    ltS23_boxOk 8 ⟨6059, 6075, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_247 :
    ltS23_boxOk 8 ⟨6075, 6091, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_248 :
    ltS23_boxOk 8 ⟨6091, 6107, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_249 :
    ltS23_boxOk 8 ⟨6107, 6123, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_250 :
    ltS23_boxOk 8 ⟨6123, 6139, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_251 :
    ltS23_boxOk 8 ⟨6139, 6155, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_252 :
    ltS23_boxOk 8 ⟨6155, 6171, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_253 :
    ltS23_boxOk 8 ⟨6171, 6187, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_254 :
    ltS23_boxOk 8 ⟨6187, 6203, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_255 :
    ltS23_boxOk 8 ⟨6203, 6219, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_256 :
    ltS23_boxOk 8 ⟨6219, 6235, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_257 :
    ltS23_boxOk 8 ⟨6235, 6251, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_258 :
    ltS23_boxOk 8 ⟨6251, 6267, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_259 :
    ltS23_boxOk 8 ⟨6267, 6283, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_260 :
    ltS23_boxOk 8 ⟨6283, 6299, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_261 :
    ltS23_boxOk 8 ⟨6299, 6315, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_262 :
    ltS23_boxOk 8 ⟨6315, 6331, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_263 :
    ltS23_boxOk 8 ⟨6331, 6347, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_264 :
    ltS23_boxOk 8 ⟨6347, 6363, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_265 :
    ltS23_boxOk 8 ⟨6363, 6379, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_266 :
    ltS23_boxOk 8 ⟨6379, 6395, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_267 :
    ltS23_boxOk 8 ⟨6395, 6411, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_268 :
    ltS23_boxOk 8 ⟨6411, 6427, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_269 :
    ltS23_boxOk 8 ⟨6427, 6443, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_270 :
    ltS23_boxOk 8 ⟨6443, 6459, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_271 :
    ltS23_boxOk 8 ⟨6459, 6475, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_272 :
    ltS23_boxOk 8 ⟨6475, 6491, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_273 :
    ltS23_boxOk 8 ⟨6491, 6507, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_274 :
    ltS23_boxOk 8 ⟨6507, 6539, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_275 :
    ltS23_boxOk 8 ⟨6539, 6571, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_276 :
    ltS23_boxOk 8 ⟨6571, 6603, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_277 :
    ltS23_boxOk 8 ⟨6603, 6635, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_278 :
    ltS23_boxOk 8 ⟨6635, 6667, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_279 :
    ltS23_boxOk 8 ⟨6667, 6699, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_280 :
    ltS23_boxOk 8 ⟨6699, 6731, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_281 :
    ltS23_boxOk 8 ⟨6731, 6763, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_282 :
    ltS23_boxOk 8 ⟨6763, 6795, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_283 :
    ltS23_boxOk 8 ⟨6795, 6827, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_284 :
    ltS23_boxOk 8 ⟨6827, 6859, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_285 :
    ltS23_boxOk 8 ⟨6859, 6891, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_286 :
    ltS23_boxOk 8 ⟨6891, 6923, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_287 :
    ltS23_boxOk 8 ⟨6923, 6955, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_288 :
    ltS23_boxOk 8 ⟨6955, 6987, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_289 :
    ltS23_boxOk 8 ⟨6987, 7019, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_290 :
    ltS23_boxOk 8 ⟨7019, 7051, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_291 :
    ltS23_boxOk 8 ⟨7051, 7083, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_292 :
    ltS23_boxOk 8 ⟨7083, 7115, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_293 :
    ltS23_boxOk 8 ⟨7115, 7147, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_294 :
    ltS23_boxOk 8 ⟨7147, 7179, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_295 :
    ltS23_boxOk 8 ⟨7179, 7211, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_296 :
    ltS23_boxOk 8 ⟨7211, 7243, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_297 :
    ltS23_boxOk 8 ⟨7243, 7275, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_298 :
    ltS23_boxOk 8 ⟨7275, 7307, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_299 :
    ltS23_boxOk 8 ⟨7307, 7339, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_300 :
    ltS23_boxOk 8 ⟨7339, 7371, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_301 :
    ltS23_boxOk 8 ⟨7371, 7403, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_302 :
    ltS23_boxOk 8 ⟨7403, 7435, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_303 :
    ltS23_boxOk 8 ⟨7435, 7467, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_304 :
    ltS23_boxOk 8 ⟨7467, 7499, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_305 :
    ltS23_boxOk 8 ⟨7499, 7531, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_306 :
    ltS23_boxOk 8 ⟨7531, 7563, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_307 :
    ltS23_boxOk 8 ⟨7563, 7627, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_308 :
    ltS23_boxOk 8 ⟨7627, 7691, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_309 :
    ltS23_boxOk 8 ⟨7691, 7755, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_310 :
    ltS23_boxOk 8 ⟨7755, 7819, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_311 :
    ltS23_boxOk 8 ⟨7819, 7883, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_312 :
    ltS23_boxOk 8 ⟨7883, 7947, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_313 :
    ltS23_boxOk 8 ⟨7947, 8011, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_314 :
    ltS23_boxOk 8 ⟨8011, 8075, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_315 :
    ltS23_boxOk 8 ⟨8075, 8139, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_316 :
    ltS23_boxOk 8 ⟨8139, 8203, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_317 :
    ltS23_boxOk 8 ⟨8203, 8267, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_318 :
    ltS23_boxOk 8 ⟨8267, 8331, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_319 :
    ltS23_boxOk 8 ⟨8331, 8395, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_320 :
    ltS23_boxOk 8 ⟨8395, 8459, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_321 :
    ltS23_boxOk 8 ⟨8459, 8523, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_322 :
    ltS23_boxOk 8 ⟨8523, 8587, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_323 :
    ltS23_boxOk 8 ⟨8587, 8651, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_324 :
    ltS23_boxOk 8 ⟨8651, 8715, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_325 :
    ltS23_boxOk 8 ⟨8715, 8779, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_326 :
    ltS23_boxOk 8 ⟨8779, 8843, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_327 :
    ltS23_boxOk 8 ⟨8843, 8907, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_328 :
    ltS23_boxOk 8 ⟨8907, 8971, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_329 :
    ltS23_boxOk 8 ⟨8971, 9035, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_330 :
    ltS23_boxOk 8 ⟨9035, 9099, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_331 :
    ltS23_boxOk 8 ⟨9099, 9163, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_332 :
    ltS23_boxOk 8 ⟨9163, 9227, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_333 :
    ltS23_boxOk 8 ⟨9227, 9291, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_334 :
    ltS23_boxOk 8 ⟨9291, 9355, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_335 :
    ltS23_boxOk 8 ⟨9355, 9483, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_336 :
    ltS23_boxOk 8 ⟨9483, 9611, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_337 :
    ltS23_boxOk 8 ⟨9611, 9739, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_338 :
    ltS23_boxOk 8 ⟨9739, 9867, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_339 :
    ltS23_boxOk 8 ⟨9867, 9995, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_340 :
    ltS23_boxOk 8 ⟨9995, 10123, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_341 :
    ltS23_boxOk 8 ⟨10123, 10251, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_342 :
    ltS23_boxOk 8 ⟨10251, 10379, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_343 :
    ltS23_boxOk 8 ⟨10379, 10507, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_344 :
    ltS23_boxOk 8 ⟨10507, 10635, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_345 :
    ltS23_boxOk 8 ⟨10635, 10763, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_346 :
    ltS23_boxOk 8 ⟨10763, 10891, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_347 :
    ltS23_boxOk 8 ⟨10891, 11019, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_348 :
    ltS23_boxOk 8 ⟨11019, 11147, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_349 :
    ltS23_boxOk 8 ⟨11147, 11275, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_350 :
    ltS23_boxOk 8 ⟨11275, 11403, 512, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_351 :
    ltS23_boxOk 8 ⟨11403, 11531, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_352 :
    ltS23_boxOk 8 ⟨11531, 11659, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_353 :
    ltS23_boxOk 8 ⟨11659, 11787, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_354 :
    ltS23_boxOk 8 ⟨11787, 11915, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_355 :
    ltS23_boxOk 8 ⟨11915, 12043, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_356 :
    ltS23_boxOk 8 ⟨12043, 12171, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_357 :
    ltS23_boxOk 8 ⟨12171, 12299, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_358 :
    ltS23_boxOk 8 ⟨12299, 12555, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_359 :
    ltS23_boxOk 8 ⟨12555, 12811, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_360 :
    ltS23_boxOk 8 ⟨12811, 13067, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_361 :
    ltS23_boxOk 8 ⟨13067, 13323, 512, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_362 :
    ltS23_boxOk 8 ⟨13323, 13579, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_363 :
    ltS23_boxOk 8 ⟨13579, 13835, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_364 :
    ltS23_boxOk 8 ⟨13835, 14091, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_365 :
    ltS23_boxOk 8 ⟨14091, 14347, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_366 :
    ltS23_boxOk 8 ⟨14347, 14603, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_367 :
    ltS23_boxOk 8 ⟨14603, 14859, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_368 :
    ltS23_boxOk 8 ⟨14859, 15115, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_369 :
    ltS23_boxOk 8 ⟨15115, 15371, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_370 :
    ltS23_boxOk 8 ⟨15371, 15627, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_371 :
    ltS23_boxOk 8 ⟨15627, 15883, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_372 :
    ltS23_boxOk 8 ⟨15883, 16139, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_373 :
    ltS23_boxOk 8 ⟨16139, 16395, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_374 :
    ltS23_boxOk 8 ⟨16395, 16651, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_375 :
    ltS23_boxOk 8 ⟨16651, 16907, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_376 :
    ltS23_boxOk 8 ⟨16907, 17163, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_377 :
    ltS23_boxOk 8 ⟨17163, 17419, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_378 :
    ltS23_boxOk 8 ⟨17419, 17675, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_379 :
    ltS23_boxOk 8 ⟨17675, 18187, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_380 :
    ltS23_boxOk 8 ⟨18187, 18699, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_381 :
    ltS23_boxOk 8 ⟨18699, 19211, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_382 :
    ltS23_boxOk 8 ⟨19211, 19723, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_383 :
    ltS23_boxOk 8 ⟨19723, 20235, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_384 :
    ltS23_boxOk 8 ⟨20235, 20747, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_385 :
    ltS23_boxOk 8 ⟨20747, 21259, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_386 :
    ltS23_boxOk 8 ⟨21259, 21771, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_387 :
    ltS23_boxOk 8 ⟨21771, 22283, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_388 :
    ltS23_boxOk 8 ⟨22283, 22795, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_389 :
    ltS23_boxOk 8 ⟨22795, 23307, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_390 :
    ltS23_boxOk 8 ⟨23307, 23819, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_391 :
    ltS23_boxOk 8 ⟨23819, 24331, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_392 :
    ltS23_boxOk 8 ⟨24331, 24843, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_393 :
    ltS23_boxOk 8 ⟨24843, 25355, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_394 :
    ltS23_boxOk 8 ⟨25355, 25867, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_395 :
    ltS23_boxOk 8 ⟨25867, 26379, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_396 :
    ltS23_boxOk 8 ⟨26379, 26891, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_397 :
    ltS23_boxOk 8 ⟨26891, 27403, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_398 :
    ltS23_boxOk 8 ⟨27403, 27915, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_399 :
    ltS23_boxOk 8 ⟨27915, 28427, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_400 :
    ltS23_boxOk 8 ⟨28427, 29451, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_401 :
    ltS23_boxOk 8 ⟨58902, 60171, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_402 :
    ltS23_boxOk 8 ⟨60171, 61440, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      4831 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      9 1 (ltS23_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_59 <|
  hr
private theorem ltS23_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      5311 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      4831 512 (ltS23_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_119 <|
  hr
private theorem ltS23_sp8_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      5619 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      5311 512 (ltS23_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_179 <|
  hr
private theorem ltS23_sp8_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      5971 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      5619 512 (ltS23_sp8_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_239 <|
  hr
private theorem ltS23_sp8_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      7339 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      5971 512 (ltS23_sp8_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_299 <|
  hr
private theorem ltS23_sp8_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      12811 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      7339 512 (ltS23_sp8_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_359 <|
  hr
private theorem ltS23_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      12811 512 ltS23_sp8_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp8_402 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS23_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      8 60 1
      9 1 ltS23_sp8_boxes = true :=
  ltS23_sp8_ok_s0 <|
  ltS23_sp8_ok_s1 <|
  ltS23_sp8_ok_s2 <|
  ltS23_sp8_ok_s3 <|
  ltS23_sp8_ok_s4 <|
  ltS23_sp8_ok_s5 <|
  ltS23_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
