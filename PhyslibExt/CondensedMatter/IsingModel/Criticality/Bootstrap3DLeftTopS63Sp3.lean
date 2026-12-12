/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS63Core

/-!
# Single Spin Chunk 3 for `[0.51590, 0.51620] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS63` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS63_sp8_0 :
    ltS63_boxOk 8 ⟨4608, 4609, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_1 :
    ltS63_boxOk 8 ⟨4609, 4611, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_2 :
    ltS63_boxOk 8 ⟨4611, 4613, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_3 :
    ltS63_boxOk 8 ⟨4613, 4617, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_4 :
    ltS63_boxOk 8 ⟨4617, 4621, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_5 :
    ltS63_boxOk 8 ⟨4621, 4625, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_6 :
    ltS63_boxOk 8 ⟨4625, 4629, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_7 :
    ltS63_boxOk 8 ⟨4629, 4633, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_8 :
    ltS63_boxOk 8 ⟨4633, 4637, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_9 :
    ltS63_boxOk 8 ⟨4637, 4641, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_10 :
    ltS63_boxOk 8 ⟨4641, 4645, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_11 :
    ltS63_boxOk 8 ⟨4645, 4653, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_12 :
    ltS63_boxOk 8 ⟨4653, 4661, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_13 :
    ltS63_boxOk 8 ⟨4661, 4669, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_14 :
    ltS63_boxOk 8 ⟨4669, 4677, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_15 :
    ltS63_boxOk 8 ⟨4677, 4685, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_16 :
    ltS63_boxOk 8 ⟨4685, 4693, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_17 :
    ltS63_boxOk 8 ⟨4693, 4701, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_18 :
    ltS63_boxOk 8 ⟨4701, 4709, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_19 :
    ltS63_boxOk 8 ⟨4709, 4717, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_20 :
    ltS63_boxOk 8 ⟨4717, 4725, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_21 :
    ltS63_boxOk 8 ⟨4725, 4733, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_22 :
    ltS63_boxOk 8 ⟨4733, 4741, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_23 :
    ltS63_boxOk 8 ⟨4741, 4749, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_24 :
    ltS63_boxOk 8 ⟨4749, 4757, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_25 :
    ltS63_boxOk 8 ⟨4757, 4765, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_26 :
    ltS63_boxOk 8 ⟨4765, 4773, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_27 :
    ltS63_boxOk 8 ⟨4773, 4789, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_28 :
    ltS63_boxOk 8 ⟨4789, 4805, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_29 :
    ltS63_boxOk 8 ⟨4805, 4821, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_30 :
    ltS63_boxOk 8 ⟨4821, 4837, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_31 :
    ltS63_boxOk 8 ⟨4837, 4853, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_32 :
    ltS63_boxOk 8 ⟨4853, 4869, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_33 :
    ltS63_boxOk 8 ⟨4869, 4885, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_34 :
    ltS63_boxOk 8 ⟨4885, 4901, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_35 :
    ltS63_boxOk 8 ⟨4901, 4917, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_36 :
    ltS63_boxOk 8 ⟨4917, 4933, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_37 :
    ltS63_boxOk 8 ⟨4933, 4949, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_38 :
    ltS63_boxOk 8 ⟨4949, 4965, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_39 :
    ltS63_boxOk 8 ⟨4965, 4981, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_40 :
    ltS63_boxOk 8 ⟨4981, 4997, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_41 :
    ltS63_boxOk 8 ⟨4997, 5013, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_42 :
    ltS63_boxOk 8 ⟨5013, 5029, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_43 :
    ltS63_boxOk 8 ⟨5029, 5045, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_44 :
    ltS63_boxOk 8 ⟨5045, 5061, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_45 :
    ltS63_boxOk 8 ⟨5061, 5077, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_46 :
    ltS63_boxOk 8 ⟨5077, 5093, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_47 :
    ltS63_boxOk 8 ⟨5093, 5109, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_48 :
    ltS63_boxOk 8 ⟨5109, 5125, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_49 :
    ltS63_boxOk 8 ⟨5125, 5141, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_50 :
    ltS63_boxOk 8 ⟨5141, 5157, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_51 :
    ltS63_boxOk 8 ⟨5157, 5173, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_52 :
    ltS63_boxOk 8 ⟨5173, 5189, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_53 :
    ltS63_boxOk 8 ⟨5189, 5205, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_54 :
    ltS63_boxOk 8 ⟨5205, 5221, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_55 :
    ltS63_boxOk 8 ⟨5221, 5237, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_56 :
    ltS63_boxOk 8 ⟨5237, 5253, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_57 :
    ltS63_boxOk 8 ⟨5253, 5269, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_58 :
    ltS63_boxOk 8 ⟨5269, 5285, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_59 :
    ltS63_boxOk 8 ⟨5285, 5301, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_60 :
    ltS63_boxOk 8 ⟨5301, 5317, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_61 :
    ltS63_boxOk 8 ⟨5317, 5333, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_62 :
    ltS63_boxOk 8 ⟨5333, 5349, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_63 :
    ltS63_boxOk 8 ⟨5349, 5365, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_64 :
    ltS63_boxOk 8 ⟨5365, 5381, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_65 :
    ltS63_boxOk 8 ⟨5381, 5397, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_66 :
    ltS63_boxOk 8 ⟨5397, 5413, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_67 :
    ltS63_boxOk 8 ⟨5413, 5421, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_68 :
    ltS63_boxOk 8 ⟨5421, 5429, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_69 :
    ltS63_boxOk 8 ⟨5429, 5437, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_70 :
    ltS63_boxOk 8 ⟨5437, 5445, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_71 :
    ltS63_boxOk 8 ⟨5445, 5453, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_72 :
    ltS63_boxOk 8 ⟨5453, 5461, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_73 :
    ltS63_boxOk 8 ⟨5461, 5469, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_74 :
    ltS63_boxOk 8 ⟨5469, 5477, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_75 :
    ltS63_boxOk 8 ⟨5477, 5485, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_76 :
    ltS63_boxOk 8 ⟨5485, 5493, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_77 :
    ltS63_boxOk 8 ⟨5493, 5501, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_78 :
    ltS63_boxOk 8 ⟨5501, 5509, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_79 :
    ltS63_boxOk 8 ⟨5509, 5517, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_80 :
    ltS63_boxOk 8 ⟨5517, 5525, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_81 :
    ltS63_boxOk 8 ⟨5525, 5533, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_82 :
    ltS63_boxOk 8 ⟨5533, 5541, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_83 :
    ltS63_boxOk 8 ⟨5541, 5549, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_84 :
    ltS63_boxOk 8 ⟨5549, 5557, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_85 :
    ltS63_boxOk 8 ⟨5557, 5565, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_86 :
    ltS63_boxOk 8 ⟨5565, 5573, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_87 :
    ltS63_boxOk 8 ⟨5573, 5581, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_88 :
    ltS63_boxOk 8 ⟨5581, 5589, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_89 :
    ltS63_boxOk 8 ⟨5589, 5597, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_90 :
    ltS63_boxOk 8 ⟨5597, 5605, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_91 :
    ltS63_boxOk 8 ⟨5605, 5609, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_92 :
    ltS63_boxOk 8 ⟨5609, 5613, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_93 :
    ltS63_boxOk 8 ⟨5613, 5617, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_94 :
    ltS63_boxOk 8 ⟨5617, 5621, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_95 :
    ltS63_boxOk 8 ⟨5621, 5625, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_96 :
    ltS63_boxOk 8 ⟨5625, 5629, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_97 :
    ltS63_boxOk 8 ⟨5629, 5633, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_98 :
    ltS63_boxOk 8 ⟨5633, 5637, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_99 :
    ltS63_boxOk 8 ⟨5637, 5641, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_100 :
    ltS63_boxOk 8 ⟨5641, 5645, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_101 :
    ltS63_boxOk 8 ⟨5645, 5649, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_102 :
    ltS63_boxOk 8 ⟨5649, 5653, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_103 :
    ltS63_boxOk 8 ⟨5653, 5661, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_104 :
    ltS63_boxOk 8 ⟨5661, 5669, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_105 :
    ltS63_boxOk 8 ⟨5669, 5677, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_106 :
    ltS63_boxOk 8 ⟨5677, 5685, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_107 :
    ltS63_boxOk 8 ⟨5685, 5693, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_108 :
    ltS63_boxOk 8 ⟨5693, 5701, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_109 :
    ltS63_boxOk 8 ⟨5701, 5709, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_110 :
    ltS63_boxOk 8 ⟨5709, 5717, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_111 :
    ltS63_boxOk 8 ⟨5717, 5725, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_112 :
    ltS63_boxOk 8 ⟨5725, 5733, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_113 :
    ltS63_boxOk 8 ⟨5733, 5741, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_114 :
    ltS63_boxOk 8 ⟨5741, 5749, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_115 :
    ltS63_boxOk 8 ⟨5749, 5757, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_116 :
    ltS63_boxOk 8 ⟨5757, 5765, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_117 :
    ltS63_boxOk 8 ⟨5765, 5773, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_118 :
    ltS63_boxOk 8 ⟨5773, 5781, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_119 :
    ltS63_boxOk 8 ⟨5781, 5789, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_120 :
    ltS63_boxOk 8 ⟨5789, 5805, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_121 :
    ltS63_boxOk 8 ⟨5805, 5821, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_122 :
    ltS63_boxOk 8 ⟨5821, 5837, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_123 :
    ltS63_boxOk 8 ⟨5837, 5853, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_124 :
    ltS63_boxOk 8 ⟨5853, 5869, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_125 :
    ltS63_boxOk 8 ⟨5869, 5885, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_126 :
    ltS63_boxOk 8 ⟨5885, 5901, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_127 :
    ltS63_boxOk 8 ⟨5901, 5917, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_128 :
    ltS63_boxOk 8 ⟨5917, 5933, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_129 :
    ltS63_boxOk 8 ⟨5933, 5949, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_130 :
    ltS63_boxOk 8 ⟨5949, 5965, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_131 :
    ltS63_boxOk 8 ⟨5965, 5981, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_132 :
    ltS63_boxOk 8 ⟨5981, 5997, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_133 :
    ltS63_boxOk 8 ⟨5997, 6013, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_134 :
    ltS63_boxOk 8 ⟨6013, 6029, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_135 :
    ltS63_boxOk 8 ⟨6029, 6045, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_136 :
    ltS63_boxOk 8 ⟨6045, 6077, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_137 :
    ltS63_boxOk 8 ⟨6077, 6109, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_138 :
    ltS63_boxOk 8 ⟨6109, 6141, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_139 :
    ltS63_boxOk 8 ⟨6141, 6173, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_140 :
    ltS63_boxOk 8 ⟨6173, 6205, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_141 :
    ltS63_boxOk 8 ⟨6205, 6237, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_142 :
    ltS63_boxOk 8 ⟨6237, 6269, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_143 :
    ltS63_boxOk 8 ⟨6269, 6301, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_144 :
    ltS63_boxOk 8 ⟨6301, 6333, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_145 :
    ltS63_boxOk 8 ⟨6333, 6365, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_146 :
    ltS63_boxOk 8 ⟨6365, 6397, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_147 :
    ltS63_boxOk 8 ⟨6397, 6429, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_148 :
    ltS63_boxOk 8 ⟨6429, 6461, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_149 :
    ltS63_boxOk 8 ⟨6461, 6493, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_150 :
    ltS63_boxOk 8 ⟨6493, 6525, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_151 :
    ltS63_boxOk 8 ⟨6525, 6557, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_152 :
    ltS63_boxOk 8 ⟨6557, 6621, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_153 :
    ltS63_boxOk 8 ⟨6621, 6685, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_154 :
    ltS63_boxOk 8 ⟨6685, 6749, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_155 :
    ltS63_boxOk 8 ⟨6749, 6813, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_156 :
    ltS63_boxOk 8 ⟨6813, 6877, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_157 :
    ltS63_boxOk 8 ⟨6877, 6941, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_158 :
    ltS63_boxOk 8 ⟨6941, 7005, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_159 :
    ltS63_boxOk 8 ⟨7005, 7069, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_160 :
    ltS63_boxOk 8 ⟨7069, 7133, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_161 :
    ltS63_boxOk 8 ⟨7133, 7197, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_162 :
    ltS63_boxOk 8 ⟨7197, 7261, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_163 :
    ltS63_boxOk 8 ⟨7261, 7325, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_164 :
    ltS63_boxOk 8 ⟨7325, 7389, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_165 :
    ltS63_boxOk 8 ⟨7389, 7453, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_166 :
    ltS63_boxOk 8 ⟨7453, 7517, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_167 :
    ltS63_boxOk 8 ⟨7517, 7581, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_168 :
    ltS63_boxOk 8 ⟨7581, 7709, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_169 :
    ltS63_boxOk 8 ⟨7709, 7837, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_170 :
    ltS63_boxOk 8 ⟨7837, 7965, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_171 :
    ltS63_boxOk 8 ⟨7965, 8093, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_172 :
    ltS63_boxOk 8 ⟨8093, 8221, 512, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_173 :
    ltS63_boxOk 8 ⟨8221, 8349, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_174 :
    ltS63_boxOk 8 ⟨8349, 8477, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_175 :
    ltS63_boxOk 8 ⟨8477, 8605, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_176 :
    ltS63_boxOk 8 ⟨8605, 8733, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_177 :
    ltS63_boxOk 8 ⟨8733, 8861, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_178 :
    ltS63_boxOk 8 ⟨8861, 8989, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_179 :
    ltS63_boxOk 8 ⟨8989, 9117, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_180 :
    ltS63_boxOk 8 ⟨9117, 9245, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_181 :
    ltS63_boxOk 8 ⟨9245, 9373, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_182 :
    ltS63_boxOk 8 ⟨9373, 9501, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_183 :
    ltS63_boxOk 8 ⟨9501, 9757, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_184 :
    ltS63_boxOk 8 ⟨9757, 10013, 512, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_185 :
    ltS63_boxOk 8 ⟨10013, 10269, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_186 :
    ltS63_boxOk 8 ⟨10269, 10525, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_187 :
    ltS63_boxOk 8 ⟨10525, 10781, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_188 :
    ltS63_boxOk 8 ⟨10781, 11037, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_189 :
    ltS63_boxOk 8 ⟨11037, 11293, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_190 :
    ltS63_boxOk 8 ⟨11293, 11549, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_191 :
    ltS63_boxOk 8 ⟨11549, 11805, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_192 :
    ltS63_boxOk 8 ⟨11805, 12061, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_193 :
    ltS63_boxOk 8 ⟨12061, 12317, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_194 :
    ltS63_boxOk 8 ⟨12317, 12573, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_195 :
    ltS63_boxOk 8 ⟨12573, 12829, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_196 :
    ltS63_boxOk 8 ⟨12829, 13085, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_197 :
    ltS63_boxOk 8 ⟨13085, 13341, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_198 :
    ltS63_boxOk 8 ⟨13341, 13853, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_199 :
    ltS63_boxOk 8 ⟨13853, 14365, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_200 :
    ltS63_boxOk 8 ⟨14365, 14877, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_201 :
    ltS63_boxOk 8 ⟨14877, 15389, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_202 :
    ltS63_boxOk 8 ⟨15389, 15901, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_203 :
    ltS63_boxOk 8 ⟨15901, 16413, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_204 :
    ltS63_boxOk 8 ⟨16413, 16925, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_205 :
    ltS63_boxOk 8 ⟨16925, 17437, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_206 :
    ltS63_boxOk 8 ⟨17437, 17949, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_207 :
    ltS63_boxOk 8 ⟨17949, 18461, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_208 :
    ltS63_boxOk 8 ⟨18461, 18973, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_209 :
    ltS63_boxOk 8 ⟨18973, 19485, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_210 :
    ltS63_boxOk 8 ⟨19485, 19997, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_211 :
    ltS63_boxOk 8 ⟨19997, 21021, 512, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_212 :
    ltS63_boxOk 8 ⟨21021, 22045, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_213 :
    ltS63_boxOk 8 ⟨22045, 23069, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_214 :
    ltS63_boxOk 8 ⟨23069, 24093, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_215 :
    ltS63_boxOk 8 ⟨24093, 25117, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_216 :
    ltS63_boxOk 8 ⟨25117, 26141, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_217 :
    ltS63_boxOk 8 ⟨26141, 27165, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_218 :
    ltS63_boxOk 8 ⟨27165, 28189, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_219 :
    ltS63_boxOk 8 ⟨28189, 29213, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_220 :
    ltS63_boxOk 8 ⟨29213, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp8_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      8 60 1
      5301 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      8 60 1
      9 1 (ltS63_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_59 <|
  hr
private theorem ltS63_sp8_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      8 60 1
      5789 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      8 60 1
      5301 512 (ltS63_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_119 <|
  hr
private theorem ltS63_sp8_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      8 60 1
      9117 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      8 60 1
      5789 512 (ltS63_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_179 <|
  hr
private theorem ltS63_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      8 60 1
      9117 512 ltS63_sp8_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp8_220 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS63_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      8 60 1
      9 1 ltS63_sp8_boxes = true :=
  ltS63_sp8_ok_s0 <|
  ltS63_sp8_ok_s1 <|
  ltS63_sp8_ok_s2 <|
  ltS63_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
