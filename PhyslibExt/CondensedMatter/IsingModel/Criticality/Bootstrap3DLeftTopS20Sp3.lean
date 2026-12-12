/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 3 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp8_0 :
    ltS20_boxOk 8 ⟨4608, 4609, 512, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_1 :
    ltS20_boxOk 8 ⟨4609, 4610, 512, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_2 :
    ltS20_boxOk 8 ⟨4610, 4611, 512, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_3 :
    ltS20_boxOk 8 ⟨4611, 4612, 512, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_4 :
    ltS20_boxOk 8 ⟨4612, 4613, 512, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_5 :
    ltS20_boxOk 8 ⟨4613, 4614, 512, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_6 :
    ltS20_boxOk 8 ⟨4614, 4615, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_7 :
    ltS20_boxOk 8 ⟨4615, 4616, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_8 :
    ltS20_boxOk 8 ⟨4616, 4617, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_9 :
    ltS20_boxOk 8 ⟨4617, 4618, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_10 :
    ltS20_boxOk 8 ⟨4618, 4619, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_11 :
    ltS20_boxOk 8 ⟨4619, 4620, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_12 :
    ltS20_boxOk 8 ⟨4620, 4621, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_13 :
    ltS20_boxOk 8 ⟨4621, 4623, 512, 24, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_14 :
    ltS20_boxOk 8 ⟨4623, 4625, 512, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_15 :
    ltS20_boxOk 8 ⟨4625, 4627, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_16 :
    ltS20_boxOk 8 ⟨4627, 4629, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_17 :
    ltS20_boxOk 8 ⟨4629, 4631, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_18 :
    ltS20_boxOk 8 ⟨4631, 4633, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_19 :
    ltS20_boxOk 8 ⟨4633, 4635, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_20 :
    ltS20_boxOk 8 ⟨4635, 4637, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_21 :
    ltS20_boxOk 8 ⟨4637, 4639, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_22 :
    ltS20_boxOk 8 ⟨4639, 4641, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_23 :
    ltS20_boxOk 8 ⟨4641, 4643, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_24 :
    ltS20_boxOk 8 ⟨4643, 4645, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_25 :
    ltS20_boxOk 8 ⟨4645, 4647, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_26 :
    ltS20_boxOk 8 ⟨4647, 4651, 512, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_27 :
    ltS20_boxOk 8 ⟨4651, 4655, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_28 :
    ltS20_boxOk 8 ⟨4655, 4659, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_29 :
    ltS20_boxOk 8 ⟨4659, 4663, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_30 :
    ltS20_boxOk 8 ⟨4663, 4667, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_31 :
    ltS20_boxOk 8 ⟨4667, 4671, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_32 :
    ltS20_boxOk 8 ⟨4671, 4675, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_33 :
    ltS20_boxOk 8 ⟨4675, 4679, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_34 :
    ltS20_boxOk 8 ⟨4679, 4683, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_35 :
    ltS20_boxOk 8 ⟨4683, 4687, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_36 :
    ltS20_boxOk 8 ⟨4687, 4691, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_37 :
    ltS20_boxOk 8 ⟨4691, 4695, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_38 :
    ltS20_boxOk 8 ⟨4695, 4699, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_39 :
    ltS20_boxOk 8 ⟨4699, 4703, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_40 :
    ltS20_boxOk 8 ⟨4703, 4707, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_41 :
    ltS20_boxOk 8 ⟨4707, 4711, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_42 :
    ltS20_boxOk 8 ⟨4711, 4715, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_43 :
    ltS20_boxOk 8 ⟨4715, 4719, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_44 :
    ltS20_boxOk 8 ⟨4719, 4723, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_45 :
    ltS20_boxOk 8 ⟨4723, 4727, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_46 :
    ltS20_boxOk 8 ⟨4727, 4735, 512, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_47 :
    ltS20_boxOk 8 ⟨4735, 4743, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_48 :
    ltS20_boxOk 8 ⟨4743, 4751, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_49 :
    ltS20_boxOk 8 ⟨4751, 4759, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_50 :
    ltS20_boxOk 8 ⟨4759, 4767, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_51 :
    ltS20_boxOk 8 ⟨4767, 4775, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_52 :
    ltS20_boxOk 8 ⟨4775, 4783, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_53 :
    ltS20_boxOk 8 ⟨4783, 4791, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_54 :
    ltS20_boxOk 8 ⟨4791, 4799, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_55 :
    ltS20_boxOk 8 ⟨4799, 4807, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_56 :
    ltS20_boxOk 8 ⟨4807, 4815, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_57 :
    ltS20_boxOk 8 ⟨4815, 4823, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_58 :
    ltS20_boxOk 8 ⟨4823, 4831, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_59 :
    ltS20_boxOk 8 ⟨4831, 4839, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_60 :
    ltS20_boxOk 8 ⟨4839, 4847, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_61 :
    ltS20_boxOk 8 ⟨4847, 4855, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_62 :
    ltS20_boxOk 8 ⟨4855, 4863, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_63 :
    ltS20_boxOk 8 ⟨4863, 4871, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_64 :
    ltS20_boxOk 8 ⟨4871, 4879, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_65 :
    ltS20_boxOk 8 ⟨4879, 4887, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_66 :
    ltS20_boxOk 8 ⟨4887, 4895, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_67 :
    ltS20_boxOk 8 ⟨4895, 4903, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_68 :
    ltS20_boxOk 8 ⟨4903, 4911, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_69 :
    ltS20_boxOk 8 ⟨4911, 4919, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_70 :
    ltS20_boxOk 8 ⟨4919, 4927, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_71 :
    ltS20_boxOk 8 ⟨4927, 4935, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_72 :
    ltS20_boxOk 8 ⟨4935, 4943, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_73 :
    ltS20_boxOk 8 ⟨4943, 4951, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_74 :
    ltS20_boxOk 8 ⟨4951, 4959, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_75 :
    ltS20_boxOk 8 ⟨4959, 4967, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_76 :
    ltS20_boxOk 8 ⟨4967, 4975, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_77 :
    ltS20_boxOk 8 ⟨4975, 4983, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_78 :
    ltS20_boxOk 8 ⟨4983, 4991, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_79 :
    ltS20_boxOk 8 ⟨4991, 4999, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_80 :
    ltS20_boxOk 8 ⟨4999, 5007, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_81 :
    ltS20_boxOk 8 ⟨5007, 5015, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_82 :
    ltS20_boxOk 8 ⟨5015, 5023, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_83 :
    ltS20_boxOk 8 ⟨5023, 5031, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_84 :
    ltS20_boxOk 8 ⟨5031, 5039, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_85 :
    ltS20_boxOk 8 ⟨5039, 5047, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_86 :
    ltS20_boxOk 8 ⟨5047, 5055, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_87 :
    ltS20_boxOk 8 ⟨5055, 5063, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_88 :
    ltS20_boxOk 8 ⟨5063, 5071, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_89 :
    ltS20_boxOk 8 ⟨5071, 5079, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_90 :
    ltS20_boxOk 8 ⟨5079, 5087, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_91 :
    ltS20_boxOk 8 ⟨5087, 5095, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_92 :
    ltS20_boxOk 8 ⟨5095, 5103, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_93 :
    ltS20_boxOk 8 ⟨5103, 5111, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_94 :
    ltS20_boxOk 8 ⟨5111, 5119, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_95 :
    ltS20_boxOk 8 ⟨5119, 5127, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_96 :
    ltS20_boxOk 8 ⟨5127, 5135, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_97 :
    ltS20_boxOk 8 ⟨5135, 5143, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_98 :
    ltS20_boxOk 8 ⟨5143, 5151, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_99 :
    ltS20_boxOk 8 ⟨5151, 5159, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_100 :
    ltS20_boxOk 8 ⟨5159, 5167, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_101 :
    ltS20_boxOk 8 ⟨5167, 5175, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_102 :
    ltS20_boxOk 8 ⟨5175, 5183, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_103 :
    ltS20_boxOk 8 ⟨5183, 5191, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_104 :
    ltS20_boxOk 8 ⟨5191, 5199, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_105 :
    ltS20_boxOk 8 ⟨5199, 5207, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_106 :
    ltS20_boxOk 8 ⟨5207, 5215, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_107 :
    ltS20_boxOk 8 ⟨5215, 5223, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_108 :
    ltS20_boxOk 8 ⟨5223, 5231, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_109 :
    ltS20_boxOk 8 ⟨5231, 5239, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_110 :
    ltS20_boxOk 8 ⟨5239, 5247, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_111 :
    ltS20_boxOk 8 ⟨5247, 5255, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_112 :
    ltS20_boxOk 8 ⟨5255, 5263, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_113 :
    ltS20_boxOk 8 ⟨5263, 5271, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_114 :
    ltS20_boxOk 8 ⟨5271, 5279, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_115 :
    ltS20_boxOk 8 ⟨5279, 5287, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_116 :
    ltS20_boxOk 8 ⟨5287, 5295, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_117 :
    ltS20_boxOk 8 ⟨5295, 5303, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_118 :
    ltS20_boxOk 8 ⟨5303, 5311, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_119 :
    ltS20_boxOk 8 ⟨5311, 5319, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_120 :
    ltS20_boxOk 8 ⟨5319, 5327, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_121 :
    ltS20_boxOk 8 ⟨5327, 5335, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_122 :
    ltS20_boxOk 8 ⟨5335, 5343, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_123 :
    ltS20_boxOk 8 ⟨5343, 5351, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_124 :
    ltS20_boxOk 8 ⟨5351, 5359, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_125 :
    ltS20_boxOk 8 ⟨5359, 5367, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_126 :
    ltS20_boxOk 8 ⟨5367, 5375, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_127 :
    ltS20_boxOk 8 ⟨5375, 5383, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_128 :
    ltS20_boxOk 8 ⟨5383, 5391, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_129 :
    ltS20_boxOk 8 ⟨5391, 5399, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_130 :
    ltS20_boxOk 8 ⟨5399, 5407, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_131 :
    ltS20_boxOk 8 ⟨5407, 5415, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_132 :
    ltS20_boxOk 8 ⟨5415, 5423, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_133 :
    ltS20_boxOk 8 ⟨5423, 5431, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_134 :
    ltS20_boxOk 8 ⟨5431, 5439, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_135 :
    ltS20_boxOk 8 ⟨5439, 5447, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_136 :
    ltS20_boxOk 8 ⟨5447, 5455, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_137 :
    ltS20_boxOk 8 ⟨5455, 5459, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_138 :
    ltS20_boxOk 8 ⟨5459, 5463, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_139 :
    ltS20_boxOk 8 ⟨5463, 5467, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_140 :
    ltS20_boxOk 8 ⟨5467, 5471, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_141 :
    ltS20_boxOk 8 ⟨5471, 5475, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_142 :
    ltS20_boxOk 8 ⟨5475, 5479, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_143 :
    ltS20_boxOk 8 ⟨5479, 5483, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_144 :
    ltS20_boxOk 8 ⟨5483, 5487, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_145 :
    ltS20_boxOk 8 ⟨5487, 5491, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_146 :
    ltS20_boxOk 8 ⟨5491, 5495, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_147 :
    ltS20_boxOk 8 ⟨5495, 5499, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_148 :
    ltS20_boxOk 8 ⟨5499, 5503, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_149 :
    ltS20_boxOk 8 ⟨5503, 5507, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_150 :
    ltS20_boxOk 8 ⟨5507, 5511, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_151 :
    ltS20_boxOk 8 ⟨5511, 5515, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_152 :
    ltS20_boxOk 8 ⟨5515, 5519, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_153 :
    ltS20_boxOk 8 ⟨5519, 5523, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_154 :
    ltS20_boxOk 8 ⟨5523, 5527, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_155 :
    ltS20_boxOk 8 ⟨5527, 5531, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_156 :
    ltS20_boxOk 8 ⟨5531, 5535, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_157 :
    ltS20_boxOk 8 ⟨5535, 5539, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_158 :
    ltS20_boxOk 8 ⟨5539, 5543, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_159 :
    ltS20_boxOk 8 ⟨5543, 5547, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_160 :
    ltS20_boxOk 8 ⟨5547, 5551, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_161 :
    ltS20_boxOk 8 ⟨5551, 5555, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_162 :
    ltS20_boxOk 8 ⟨5555, 5559, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_163 :
    ltS20_boxOk 8 ⟨5559, 5563, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_164 :
    ltS20_boxOk 8 ⟨5563, 5567, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_165 :
    ltS20_boxOk 8 ⟨5567, 5571, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_166 :
    ltS20_boxOk 8 ⟨5571, 5575, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_167 :
    ltS20_boxOk 8 ⟨5575, 5579, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_168 :
    ltS20_boxOk 8 ⟨5579, 5583, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_169 :
    ltS20_boxOk 8 ⟨5583, 5587, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_170 :
    ltS20_boxOk 8 ⟨5587, 5591, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_171 :
    ltS20_boxOk 8 ⟨5591, 5595, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_172 :
    ltS20_boxOk 8 ⟨5595, 5599, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_173 :
    ltS20_boxOk 8 ⟨5599, 5603, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_174 :
    ltS20_boxOk 8 ⟨5603, 5607, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_175 :
    ltS20_boxOk 8 ⟨5607, 5611, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_176 :
    ltS20_boxOk 8 ⟨5611, 5615, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_177 :
    ltS20_boxOk 8 ⟨5615, 5619, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_178 :
    ltS20_boxOk 8 ⟨5619, 5623, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_179 :
    ltS20_boxOk 8 ⟨5623, 5627, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_180 :
    ltS20_boxOk 8 ⟨5627, 5631, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_181 :
    ltS20_boxOk 8 ⟨5631, 5635, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_182 :
    ltS20_boxOk 8 ⟨5635, 5639, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_183 :
    ltS20_boxOk 8 ⟨5639, 5643, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_184 :
    ltS20_boxOk 8 ⟨5643, 5647, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_185 :
    ltS20_boxOk 8 ⟨5647, 5651, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_186 :
    ltS20_boxOk 8 ⟨5651, 5655, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_187 :
    ltS20_boxOk 8 ⟨5655, 5659, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_188 :
    ltS20_boxOk 8 ⟨5659, 5663, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_189 :
    ltS20_boxOk 8 ⟨5663, 5667, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_190 :
    ltS20_boxOk 8 ⟨5667, 5671, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_191 :
    ltS20_boxOk 8 ⟨5671, 5675, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_192 :
    ltS20_boxOk 8 ⟨5675, 5679, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_193 :
    ltS20_boxOk 8 ⟨5679, 5683, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_194 :
    ltS20_boxOk 8 ⟨5683, 5687, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_195 :
    ltS20_boxOk 8 ⟨5687, 5691, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_196 :
    ltS20_boxOk 8 ⟨5691, 5695, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_197 :
    ltS20_boxOk 8 ⟨5695, 5699, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_198 :
    ltS20_boxOk 8 ⟨5699, 5703, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_199 :
    ltS20_boxOk 8 ⟨5703, 5707, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_200 :
    ltS20_boxOk 8 ⟨5707, 5711, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_201 :
    ltS20_boxOk 8 ⟨5711, 5715, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_202 :
    ltS20_boxOk 8 ⟨5715, 5719, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_203 :
    ltS20_boxOk 8 ⟨5719, 5723, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_204 :
    ltS20_boxOk 8 ⟨5723, 5727, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_205 :
    ltS20_boxOk 8 ⟨5727, 5731, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_206 :
    ltS20_boxOk 8 ⟨5731, 5739, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_207 :
    ltS20_boxOk 8 ⟨5739, 5747, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_208 :
    ltS20_boxOk 8 ⟨5747, 5755, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_209 :
    ltS20_boxOk 8 ⟨5755, 5763, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_210 :
    ltS20_boxOk 8 ⟨5763, 5771, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_211 :
    ltS20_boxOk 8 ⟨5771, 5779, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_212 :
    ltS20_boxOk 8 ⟨5779, 5787, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_213 :
    ltS20_boxOk 8 ⟨5787, 5795, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_214 :
    ltS20_boxOk 8 ⟨5795, 5803, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_215 :
    ltS20_boxOk 8 ⟨5803, 5811, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_216 :
    ltS20_boxOk 8 ⟨5811, 5819, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_217 :
    ltS20_boxOk 8 ⟨5819, 5827, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_218 :
    ltS20_boxOk 8 ⟨5827, 5835, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_219 :
    ltS20_boxOk 8 ⟨5835, 5843, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_220 :
    ltS20_boxOk 8 ⟨5843, 5851, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_221 :
    ltS20_boxOk 8 ⟨5851, 5859, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_222 :
    ltS20_boxOk 8 ⟨5859, 5867, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_223 :
    ltS20_boxOk 8 ⟨5867, 5875, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_224 :
    ltS20_boxOk 8 ⟨5875, 5883, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_225 :
    ltS20_boxOk 8 ⟨5883, 5891, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_226 :
    ltS20_boxOk 8 ⟨5891, 5899, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_227 :
    ltS20_boxOk 8 ⟨5899, 5907, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_228 :
    ltS20_boxOk 8 ⟨5907, 5915, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_229 :
    ltS20_boxOk 8 ⟨5915, 5923, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_230 :
    ltS20_boxOk 8 ⟨5923, 5931, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_231 :
    ltS20_boxOk 8 ⟨5931, 5939, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_232 :
    ltS20_boxOk 8 ⟨5939, 5947, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_233 :
    ltS20_boxOk 8 ⟨5947, 5955, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_234 :
    ltS20_boxOk 8 ⟨5955, 5963, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_235 :
    ltS20_boxOk 8 ⟨5963, 5971, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_236 :
    ltS20_boxOk 8 ⟨5971, 5987, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_237 :
    ltS20_boxOk 8 ⟨5987, 6003, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_238 :
    ltS20_boxOk 8 ⟨6003, 6019, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_239 :
    ltS20_boxOk 8 ⟨6019, 6035, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_240 :
    ltS20_boxOk 8 ⟨6035, 6051, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_241 :
    ltS20_boxOk 8 ⟨6051, 6067, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_242 :
    ltS20_boxOk 8 ⟨6067, 6083, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_243 :
    ltS20_boxOk 8 ⟨6083, 6099, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_244 :
    ltS20_boxOk 8 ⟨6099, 6115, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_245 :
    ltS20_boxOk 8 ⟨6115, 6131, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_246 :
    ltS20_boxOk 8 ⟨6131, 6147, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_247 :
    ltS20_boxOk 8 ⟨6147, 6163, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_248 :
    ltS20_boxOk 8 ⟨6163, 6179, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_249 :
    ltS20_boxOk 8 ⟨6179, 6195, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_250 :
    ltS20_boxOk 8 ⟨6195, 6211, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_251 :
    ltS20_boxOk 8 ⟨6211, 6227, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_252 :
    ltS20_boxOk 8 ⟨6227, 6243, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_253 :
    ltS20_boxOk 8 ⟨6243, 6259, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_254 :
    ltS20_boxOk 8 ⟨6259, 6275, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_255 :
    ltS20_boxOk 8 ⟨6275, 6291, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_256 :
    ltS20_boxOk 8 ⟨6291, 6307, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_257 :
    ltS20_boxOk 8 ⟨6307, 6323, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_258 :
    ltS20_boxOk 8 ⟨6323, 6339, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_259 :
    ltS20_boxOk 8 ⟨6339, 6355, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_260 :
    ltS20_boxOk 8 ⟨6355, 6371, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_261 :
    ltS20_boxOk 8 ⟨6371, 6387, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_262 :
    ltS20_boxOk 8 ⟨6387, 6403, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_263 :
    ltS20_boxOk 8 ⟨6403, 6419, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_264 :
    ltS20_boxOk 8 ⟨6419, 6435, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_265 :
    ltS20_boxOk 8 ⟨6435, 6451, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_266 :
    ltS20_boxOk 8 ⟨6451, 6467, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_267 :
    ltS20_boxOk 8 ⟨6467, 6483, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_268 :
    ltS20_boxOk 8 ⟨6483, 6499, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_269 :
    ltS20_boxOk 8 ⟨6499, 6531, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_270 :
    ltS20_boxOk 8 ⟨6531, 6563, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_271 :
    ltS20_boxOk 8 ⟨6563, 6595, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_272 :
    ltS20_boxOk 8 ⟨6595, 6627, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_273 :
    ltS20_boxOk 8 ⟨6627, 6659, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_274 :
    ltS20_boxOk 8 ⟨6659, 6691, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_275 :
    ltS20_boxOk 8 ⟨6691, 6723, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_276 :
    ltS20_boxOk 8 ⟨6723, 6755, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_277 :
    ltS20_boxOk 8 ⟨6755, 6787, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_278 :
    ltS20_boxOk 8 ⟨6787, 6819, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_279 :
    ltS20_boxOk 8 ⟨6819, 6851, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_280 :
    ltS20_boxOk 8 ⟨6851, 6883, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_281 :
    ltS20_boxOk 8 ⟨6883, 6915, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_282 :
    ltS20_boxOk 8 ⟨6915, 6947, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_283 :
    ltS20_boxOk 8 ⟨6947, 6979, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_284 :
    ltS20_boxOk 8 ⟨6979, 7011, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_285 :
    ltS20_boxOk 8 ⟨7011, 7043, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_286 :
    ltS20_boxOk 8 ⟨7043, 7075, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_287 :
    ltS20_boxOk 8 ⟨7075, 7107, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_288 :
    ltS20_boxOk 8 ⟨7107, 7139, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_289 :
    ltS20_boxOk 8 ⟨7139, 7171, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_290 :
    ltS20_boxOk 8 ⟨7171, 7203, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_291 :
    ltS20_boxOk 8 ⟨7203, 7235, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_292 :
    ltS20_boxOk 8 ⟨7235, 7267, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_293 :
    ltS20_boxOk 8 ⟨7267, 7299, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_294 :
    ltS20_boxOk 8 ⟨7299, 7331, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_295 :
    ltS20_boxOk 8 ⟨7331, 7363, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_296 :
    ltS20_boxOk 8 ⟨7363, 7395, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_297 :
    ltS20_boxOk 8 ⟨7395, 7427, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_298 :
    ltS20_boxOk 8 ⟨7427, 7459, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_299 :
    ltS20_boxOk 8 ⟨7459, 7491, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_300 :
    ltS20_boxOk 8 ⟨7491, 7523, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_301 :
    ltS20_boxOk 8 ⟨7523, 7555, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_302 :
    ltS20_boxOk 8 ⟨7555, 7619, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_303 :
    ltS20_boxOk 8 ⟨7619, 7683, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_304 :
    ltS20_boxOk 8 ⟨7683, 7747, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_305 :
    ltS20_boxOk 8 ⟨7747, 7811, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_306 :
    ltS20_boxOk 8 ⟨7811, 7875, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_307 :
    ltS20_boxOk 8 ⟨7875, 7939, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_308 :
    ltS20_boxOk 8 ⟨7939, 8003, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_309 :
    ltS20_boxOk 8 ⟨8003, 8067, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_310 :
    ltS20_boxOk 8 ⟨8067, 8131, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_311 :
    ltS20_boxOk 8 ⟨8131, 8195, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_312 :
    ltS20_boxOk 8 ⟨8195, 8259, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_313 :
    ltS20_boxOk 8 ⟨8259, 8323, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_314 :
    ltS20_boxOk 8 ⟨8323, 8387, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_315 :
    ltS20_boxOk 8 ⟨8387, 8451, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_316 :
    ltS20_boxOk 8 ⟨8451, 8515, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_317 :
    ltS20_boxOk 8 ⟨8515, 8579, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_318 :
    ltS20_boxOk 8 ⟨8579, 8643, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_319 :
    ltS20_boxOk 8 ⟨8643, 8707, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_320 :
    ltS20_boxOk 8 ⟨8707, 8771, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_321 :
    ltS20_boxOk 8 ⟨8771, 8835, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_322 :
    ltS20_boxOk 8 ⟨8835, 8899, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_323 :
    ltS20_boxOk 8 ⟨8899, 8963, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_324 :
    ltS20_boxOk 8 ⟨8963, 9027, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_325 :
    ltS20_boxOk 8 ⟨9027, 9091, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_326 :
    ltS20_boxOk 8 ⟨9091, 9155, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_327 :
    ltS20_boxOk 8 ⟨9155, 9219, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_328 :
    ltS20_boxOk 8 ⟨9219, 9283, 512, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_329 :
    ltS20_boxOk 8 ⟨9283, 9347, 512, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_330 :
    ltS20_boxOk 8 ⟨9347, 9475, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_331 :
    ltS20_boxOk 8 ⟨9475, 9603, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_332 :
    ltS20_boxOk 8 ⟨9603, 9731, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_333 :
    ltS20_boxOk 8 ⟨9731, 9859, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_334 :
    ltS20_boxOk 8 ⟨9859, 9987, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_335 :
    ltS20_boxOk 8 ⟨9987, 10115, 512, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_336 :
    ltS20_boxOk 8 ⟨10115, 10243, 512, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_337 :
    ltS20_boxOk 8 ⟨10243, 10371, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_338 :
    ltS20_boxOk 8 ⟨10371, 10499, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_339 :
    ltS20_boxOk 8 ⟨10499, 10627, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_340 :
    ltS20_boxOk 8 ⟨10627, 10755, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_341 :
    ltS20_boxOk 8 ⟨10755, 10883, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_342 :
    ltS20_boxOk 8 ⟨10883, 11011, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_343 :
    ltS20_boxOk 8 ⟨11011, 11139, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_344 :
    ltS20_boxOk 8 ⟨11139, 11267, 512, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_345 :
    ltS20_boxOk 8 ⟨11267, 11395, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_346 :
    ltS20_boxOk 8 ⟨11395, 11523, 512, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_347 :
    ltS20_boxOk 8 ⟨11523, 11651, 512, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_348 :
    ltS20_boxOk 8 ⟨11651, 11779, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_349 :
    ltS20_boxOk 8 ⟨11779, 11907, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_350 :
    ltS20_boxOk 8 ⟨11907, 12035, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_351 :
    ltS20_boxOk 8 ⟨12035, 12163, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_352 :
    ltS20_boxOk 8 ⟨12163, 12291, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_353 :
    ltS20_boxOk 8 ⟨12291, 12547, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_354 :
    ltS20_boxOk 8 ⟨12547, 12803, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_355 :
    ltS20_boxOk 8 ⟨12803, 13059, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_356 :
    ltS20_boxOk 8 ⟨13059, 13315, 512, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_357 :
    ltS20_boxOk 8 ⟨13315, 13571, 512, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_358 :
    ltS20_boxOk 8 ⟨13571, 13827, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_359 :
    ltS20_boxOk 8 ⟨13827, 14083, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_360 :
    ltS20_boxOk 8 ⟨14083, 14339, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_361 :
    ltS20_boxOk 8 ⟨14339, 14595, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_362 :
    ltS20_boxOk 8 ⟨14595, 14851, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_363 :
    ltS20_boxOk 8 ⟨14851, 15107, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_364 :
    ltS20_boxOk 8 ⟨15107, 15363, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_365 :
    ltS20_boxOk 8 ⟨15363, 15619, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_366 :
    ltS20_boxOk 8 ⟨15619, 15875, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_367 :
    ltS20_boxOk 8 ⟨15875, 16131, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_368 :
    ltS20_boxOk 8 ⟨16131, 16387, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_369 :
    ltS20_boxOk 8 ⟨16387, 16643, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_370 :
    ltS20_boxOk 8 ⟨16643, 16899, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_371 :
    ltS20_boxOk 8 ⟨16899, 17155, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_372 :
    ltS20_boxOk 8 ⟨17155, 17411, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_373 :
    ltS20_boxOk 8 ⟨17411, 17667, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_374 :
    ltS20_boxOk 8 ⟨17667, 18179, 512, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_375 :
    ltS20_boxOk 8 ⟨18179, 18691, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_376 :
    ltS20_boxOk 8 ⟨18691, 19203, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_377 :
    ltS20_boxOk 8 ⟨19203, 19715, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_378 :
    ltS20_boxOk 8 ⟨19715, 20227, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_379 :
    ltS20_boxOk 8 ⟨20227, 20739, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_380 :
    ltS20_boxOk 8 ⟨20739, 21251, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_381 :
    ltS20_boxOk 8 ⟨21251, 21763, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_382 :
    ltS20_boxOk 8 ⟨21763, 22275, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_383 :
    ltS20_boxOk 8 ⟨22275, 22787, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_384 :
    ltS20_boxOk 8 ⟨22787, 23299, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_385 :
    ltS20_boxOk 8 ⟨23299, 23811, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_386 :
    ltS20_boxOk 8 ⟨23811, 24323, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_387 :
    ltS20_boxOk 8 ⟨24323, 24835, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_388 :
    ltS20_boxOk 8 ⟨24835, 25347, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_389 :
    ltS20_boxOk 8 ⟨25347, 25859, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_390 :
    ltS20_boxOk 8 ⟨25859, 26371, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_391 :
    ltS20_boxOk 8 ⟨26371, 26883, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_392 :
    ltS20_boxOk 8 ⟨26883, 27395, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_393 :
    ltS20_boxOk 8 ⟨27395, 27907, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_394 :
    ltS20_boxOk 8 ⟨27907, 28672, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      4839 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      9 1 (ltS20_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_59 <|
  hr
private theorem ltS20_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      5319 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      4839 512 (ltS20_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_119 <|
  hr
private theorem ltS20_sp8_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      5627 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      5319 512 (ltS20_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_179 <|
  hr
private theorem ltS20_sp8_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      6035 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      5627 512 (ltS20_sp8_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_239 <|
  hr
private theorem ltS20_sp8_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      7491 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      6035 512 (ltS20_sp8_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_299 <|
  hr
private theorem ltS20_sp8_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      14083 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      7491 512 (ltS20_sp8_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_359 <|
  hr
private theorem ltS20_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      14083 512 ltS20_sp8_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp8_394 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      8 56 1
      9 1 ltS20_sp8_boxes = true :=
  ltS20_sp8_ok_s0 <|
  ltS20_sp8_ok_s1 <|
  ltS20_sp8_ok_s2 <|
  ltS20_sp8_ok_s3 <|
  ltS20_sp8_ok_s4 <|
  ltS20_sp8_ok_s5 <|
  ltS20_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
