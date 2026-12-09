/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS27Core

/-!
# Single Spin Chunk 4 for `[0.505550, 0.505700] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS27` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS27_sp10_0 :
    ltS27_boxOk 10 ⟨5632, 5633, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_1 :
    ltS27_boxOk 10 ⟨5633, 5634, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_2 :
    ltS27_boxOk 10 ⟨5634, 5635, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_3 :
    ltS27_boxOk 10 ⟨5635, 5636, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_4 :
    ltS27_boxOk 10 ⟨5636, 5637, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_5 :
    ltS27_boxOk 10 ⟨5637, 5638, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_6 :
    ltS27_boxOk 10 ⟨5638, 5639, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_7 :
    ltS27_boxOk 10 ⟨5639, 5640, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_8 :
    ltS27_boxOk 10 ⟨5640, 5641, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_9 :
    ltS27_boxOk 10 ⟨5641, 5642, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_10 :
    ltS27_boxOk 10 ⟨5642, 5643, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_11 :
    ltS27_boxOk 10 ⟨5643, 5644, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_12 :
    ltS27_boxOk 10 ⟨5644, 5645, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_13 :
    ltS27_boxOk 10 ⟨5645, 5646, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_14 :
    ltS27_boxOk 10 ⟨5646, 5647, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_15 :
    ltS27_boxOk 10 ⟨5647, 5648, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_16 :
    ltS27_boxOk 10 ⟨5648, 5649, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_17 :
    ltS27_boxOk 10 ⟨5649, 5650, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_18 :
    ltS27_boxOk 10 ⟨5650, 5651, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_19 :
    ltS27_boxOk 10 ⟨5651, 5652, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_20 :
    ltS27_boxOk 10 ⟨5652, 5653, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_21 :
    ltS27_boxOk 10 ⟨5653, 5654, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_22 :
    ltS27_boxOk 10 ⟨5654, 5655, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_23 :
    ltS27_boxOk 10 ⟨5655, 5656, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_24 :
    ltS27_boxOk 10 ⟨5656, 5657, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_25 :
    ltS27_boxOk 10 ⟨5657, 5658, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_26 :
    ltS27_boxOk 10 ⟨5658, 5659, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_27 :
    ltS27_boxOk 10 ⟨5659, 5660, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_28 :
    ltS27_boxOk 10 ⟨5660, 5661, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_29 :
    ltS27_boxOk 10 ⟨5661, 5662, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_30 :
    ltS27_boxOk 10 ⟨5662, 5663, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_31 :
    ltS27_boxOk 10 ⟨5663, 5665, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_32 :
    ltS27_boxOk 10 ⟨5665, 5667, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_33 :
    ltS27_boxOk 10 ⟨5667, 5669, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_34 :
    ltS27_boxOk 10 ⟨5669, 5671, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_35 :
    ltS27_boxOk 10 ⟨5671, 5673, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_36 :
    ltS27_boxOk 10 ⟨5673, 5675, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_37 :
    ltS27_boxOk 10 ⟨5675, 5677, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_38 :
    ltS27_boxOk 10 ⟨5677, 5679, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_39 :
    ltS27_boxOk 10 ⟨5679, 5681, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_40 :
    ltS27_boxOk 10 ⟨5681, 5683, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_41 :
    ltS27_boxOk 10 ⟨5683, 5685, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_42 :
    ltS27_boxOk 10 ⟨5685, 5687, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_43 :
    ltS27_boxOk 10 ⟨5687, 5689, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_44 :
    ltS27_boxOk 10 ⟨5689, 5691, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_45 :
    ltS27_boxOk 10 ⟨5691, 5693, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_46 :
    ltS27_boxOk 10 ⟨5693, 5695, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_47 :
    ltS27_boxOk 10 ⟨5695, 5697, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_48 :
    ltS27_boxOk 10 ⟨5697, 5699, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_49 :
    ltS27_boxOk 10 ⟨5699, 5703, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_50 :
    ltS27_boxOk 10 ⟨5703, 5707, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_51 :
    ltS27_boxOk 10 ⟨5707, 5711, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_52 :
    ltS27_boxOk 10 ⟨5711, 5715, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_53 :
    ltS27_boxOk 10 ⟨5715, 5719, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_54 :
    ltS27_boxOk 10 ⟨5719, 5723, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_55 :
    ltS27_boxOk 10 ⟨5723, 5727, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_56 :
    ltS27_boxOk 10 ⟨5727, 5731, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_57 :
    ltS27_boxOk 10 ⟨5731, 5735, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_58 :
    ltS27_boxOk 10 ⟨5735, 5739, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_59 :
    ltS27_boxOk 10 ⟨5739, 5743, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_60 :
    ltS27_boxOk 10 ⟨5743, 5747, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_61 :
    ltS27_boxOk 10 ⟨5747, 5751, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_62 :
    ltS27_boxOk 10 ⟨5751, 5755, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_63 :
    ltS27_boxOk 10 ⟨5755, 5759, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_64 :
    ltS27_boxOk 10 ⟨5759, 5763, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_65 :
    ltS27_boxOk 10 ⟨5763, 5767, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_66 :
    ltS27_boxOk 10 ⟨5767, 5771, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_67 :
    ltS27_boxOk 10 ⟨5771, 5775, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_68 :
    ltS27_boxOk 10 ⟨5775, 5779, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_69 :
    ltS27_boxOk 10 ⟨5779, 5783, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_70 :
    ltS27_boxOk 10 ⟨5783, 5787, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_71 :
    ltS27_boxOk 10 ⟨5787, 5791, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_72 :
    ltS27_boxOk 10 ⟨5791, 5795, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_73 :
    ltS27_boxOk 10 ⟨5795, 5799, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_74 :
    ltS27_boxOk 10 ⟨5799, 5803, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_75 :
    ltS27_boxOk 10 ⟨5803, 5807, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_76 :
    ltS27_boxOk 10 ⟨5807, 5811, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_77 :
    ltS27_boxOk 10 ⟨5811, 5815, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_78 :
    ltS27_boxOk 10 ⟨5815, 5819, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_79 :
    ltS27_boxOk 10 ⟨5819, 5823, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_80 :
    ltS27_boxOk 10 ⟨5823, 5827, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_81 :
    ltS27_boxOk 10 ⟨5827, 5835, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_82 :
    ltS27_boxOk 10 ⟨5835, 5843, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_83 :
    ltS27_boxOk 10 ⟨5843, 5851, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_84 :
    ltS27_boxOk 10 ⟨5851, 5859, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_85 :
    ltS27_boxOk 10 ⟨5859, 5867, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_86 :
    ltS27_boxOk 10 ⟨5867, 5875, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_87 :
    ltS27_boxOk 10 ⟨5875, 5883, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_88 :
    ltS27_boxOk 10 ⟨5883, 5891, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_89 :
    ltS27_boxOk 10 ⟨5891, 5899, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_90 :
    ltS27_boxOk 10 ⟨5899, 5907, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_91 :
    ltS27_boxOk 10 ⟨5907, 5915, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_92 :
    ltS27_boxOk 10 ⟨5915, 5923, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_93 :
    ltS27_boxOk 10 ⟨5923, 5931, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_94 :
    ltS27_boxOk 10 ⟨5931, 5939, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_95 :
    ltS27_boxOk 10 ⟨5939, 5947, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_96 :
    ltS27_boxOk 10 ⟨5947, 5955, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_97 :
    ltS27_boxOk 10 ⟨5955, 5963, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_98 :
    ltS27_boxOk 10 ⟨5963, 5971, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_99 :
    ltS27_boxOk 10 ⟨5971, 5979, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_100 :
    ltS27_boxOk 10 ⟨5979, 5987, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_101 :
    ltS27_boxOk 10 ⟨5987, 5995, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_102 :
    ltS27_boxOk 10 ⟨5995, 6003, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_103 :
    ltS27_boxOk 10 ⟨6003, 6011, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_104 :
    ltS27_boxOk 10 ⟨6011, 6019, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_105 :
    ltS27_boxOk 10 ⟨6019, 6027, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_106 :
    ltS27_boxOk 10 ⟨6027, 6035, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_107 :
    ltS27_boxOk 10 ⟨6035, 6043, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_108 :
    ltS27_boxOk 10 ⟨6043, 6051, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_109 :
    ltS27_boxOk 10 ⟨6051, 6059, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_110 :
    ltS27_boxOk 10 ⟨6059, 6067, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_111 :
    ltS27_boxOk 10 ⟨6067, 6075, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_112 :
    ltS27_boxOk 10 ⟨6075, 6083, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_113 :
    ltS27_boxOk 10 ⟨6083, 6091, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_114 :
    ltS27_boxOk 10 ⟨6091, 6099, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_115 :
    ltS27_boxOk 10 ⟨6099, 6107, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_116 :
    ltS27_boxOk 10 ⟨6107, 6115, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_117 :
    ltS27_boxOk 10 ⟨6115, 6123, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_118 :
    ltS27_boxOk 10 ⟨6123, 6131, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_119 :
    ltS27_boxOk 10 ⟨6131, 6139, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_120 :
    ltS27_boxOk 10 ⟨6139, 6147, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_121 :
    ltS27_boxOk 10 ⟨6147, 6155, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_122 :
    ltS27_boxOk 10 ⟨6155, 6163, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_123 :
    ltS27_boxOk 10 ⟨6163, 6171, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_124 :
    ltS27_boxOk 10 ⟨6171, 6179, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_125 :
    ltS27_boxOk 10 ⟨6179, 6187, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_126 :
    ltS27_boxOk 10 ⟨6187, 6195, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_127 :
    ltS27_boxOk 10 ⟨6195, 6203, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_128 :
    ltS27_boxOk 10 ⟨6203, 6211, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_129 :
    ltS27_boxOk 10 ⟨6211, 6219, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_130 :
    ltS27_boxOk 10 ⟨6219, 6227, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_131 :
    ltS27_boxOk 10 ⟨6227, 6235, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_132 :
    ltS27_boxOk 10 ⟨6235, 6243, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_133 :
    ltS27_boxOk 10 ⟨6243, 6251, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_134 :
    ltS27_boxOk 10 ⟨6251, 6259, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_135 :
    ltS27_boxOk 10 ⟨6259, 6267, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_136 :
    ltS27_boxOk 10 ⟨6267, 6275, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_137 :
    ltS27_boxOk 10 ⟨6275, 6283, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_138 :
    ltS27_boxOk 10 ⟨6283, 6291, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_139 :
    ltS27_boxOk 10 ⟨6291, 6299, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_140 :
    ltS27_boxOk 10 ⟨6299, 6307, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_141 :
    ltS27_boxOk 10 ⟨6307, 6315, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_142 :
    ltS27_boxOk 10 ⟨6315, 6323, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_143 :
    ltS27_boxOk 10 ⟨6323, 6331, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_144 :
    ltS27_boxOk 10 ⟨6331, 6339, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_145 :
    ltS27_boxOk 10 ⟨6339, 6347, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_146 :
    ltS27_boxOk 10 ⟨6347, 6355, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_147 :
    ltS27_boxOk 10 ⟨6355, 6363, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_148 :
    ltS27_boxOk 10 ⟨6363, 6371, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_149 :
    ltS27_boxOk 10 ⟨6371, 6379, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_150 :
    ltS27_boxOk 10 ⟨6379, 6387, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_151 :
    ltS27_boxOk 10 ⟨6387, 6395, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_152 :
    ltS27_boxOk 10 ⟨6395, 6403, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_153 :
    ltS27_boxOk 10 ⟨6403, 6411, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_154 :
    ltS27_boxOk 10 ⟨6411, 6419, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_155 :
    ltS27_boxOk 10 ⟨6419, 6427, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_156 :
    ltS27_boxOk 10 ⟨6427, 6435, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_157 :
    ltS27_boxOk 10 ⟨6435, 6443, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_158 :
    ltS27_boxOk 10 ⟨6443, 6451, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_159 :
    ltS27_boxOk 10 ⟨6451, 6459, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_160 :
    ltS27_boxOk 10 ⟨6459, 6467, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_161 :
    ltS27_boxOk 10 ⟨6467, 6475, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_162 :
    ltS27_boxOk 10 ⟨6475, 6483, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_163 :
    ltS27_boxOk 10 ⟨6483, 6491, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_164 :
    ltS27_boxOk 10 ⟨6491, 6507, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_165 :
    ltS27_boxOk 10 ⟨6507, 6523, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_166 :
    ltS27_boxOk 10 ⟨6523, 6539, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_167 :
    ltS27_boxOk 10 ⟨6539, 6555, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_168 :
    ltS27_boxOk 10 ⟨6555, 6571, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_169 :
    ltS27_boxOk 10 ⟨6571, 6587, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_170 :
    ltS27_boxOk 10 ⟨6587, 6603, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_171 :
    ltS27_boxOk 10 ⟨6603, 6619, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_172 :
    ltS27_boxOk 10 ⟨6619, 6635, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_173 :
    ltS27_boxOk 10 ⟨6635, 6651, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_174 :
    ltS27_boxOk 10 ⟨6651, 6667, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_175 :
    ltS27_boxOk 10 ⟨6667, 6683, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_176 :
    ltS27_boxOk 10 ⟨6683, 6699, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_177 :
    ltS27_boxOk 10 ⟨6699, 6715, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_178 :
    ltS27_boxOk 10 ⟨6715, 6731, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_179 :
    ltS27_boxOk 10 ⟨6731, 6747, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_180 :
    ltS27_boxOk 10 ⟨6747, 6763, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_181 :
    ltS27_boxOk 10 ⟨6763, 6779, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_182 :
    ltS27_boxOk 10 ⟨6779, 6795, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_183 :
    ltS27_boxOk 10 ⟨6795, 6811, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_184 :
    ltS27_boxOk 10 ⟨6811, 6827, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_185 :
    ltS27_boxOk 10 ⟨6827, 6843, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_186 :
    ltS27_boxOk 10 ⟨6843, 6859, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_187 :
    ltS27_boxOk 10 ⟨6859, 6875, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_188 :
    ltS27_boxOk 10 ⟨6875, 6891, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_189 :
    ltS27_boxOk 10 ⟨6891, 6907, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_190 :
    ltS27_boxOk 10 ⟨6907, 6923, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_191 :
    ltS27_boxOk 10 ⟨6923, 6939, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_192 :
    ltS27_boxOk 10 ⟨6939, 6955, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_193 :
    ltS27_boxOk 10 ⟨6955, 6971, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_194 :
    ltS27_boxOk 10 ⟨6971, 6987, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_195 :
    ltS27_boxOk 10 ⟨6987, 7003, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_196 :
    ltS27_boxOk 10 ⟨7003, 7019, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_197 :
    ltS27_boxOk 10 ⟨7019, 7035, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_198 :
    ltS27_boxOk 10 ⟨7035, 7051, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_199 :
    ltS27_boxOk 10 ⟨7051, 7067, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_200 :
    ltS27_boxOk 10 ⟨7067, 7083, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_201 :
    ltS27_boxOk 10 ⟨7083, 7099, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_202 :
    ltS27_boxOk 10 ⟨7099, 7115, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_203 :
    ltS27_boxOk 10 ⟨7115, 7147, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_204 :
    ltS27_boxOk 10 ⟨7147, 7179, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_205 :
    ltS27_boxOk 10 ⟨7179, 7211, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_206 :
    ltS27_boxOk 10 ⟨7211, 7243, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_207 :
    ltS27_boxOk 10 ⟨7243, 7275, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_208 :
    ltS27_boxOk 10 ⟨7275, 7307, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_209 :
    ltS27_boxOk 10 ⟨7307, 7339, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_210 :
    ltS27_boxOk 10 ⟨7339, 7371, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_211 :
    ltS27_boxOk 10 ⟨7371, 7403, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_212 :
    ltS27_boxOk 10 ⟨7403, 7435, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_213 :
    ltS27_boxOk 10 ⟨7435, 7467, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_214 :
    ltS27_boxOk 10 ⟨7467, 7499, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_215 :
    ltS27_boxOk 10 ⟨7499, 7531, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_216 :
    ltS27_boxOk 10 ⟨7531, 7563, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_217 :
    ltS27_boxOk 10 ⟨7563, 7595, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_218 :
    ltS27_boxOk 10 ⟨7595, 7627, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_219 :
    ltS27_boxOk 10 ⟨7627, 7659, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_220 :
    ltS27_boxOk 10 ⟨7659, 7691, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_221 :
    ltS27_boxOk 10 ⟨7691, 7723, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_222 :
    ltS27_boxOk 10 ⟨7723, 7755, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_223 :
    ltS27_boxOk 10 ⟨7755, 7787, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_224 :
    ltS27_boxOk 10 ⟨7787, 7819, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_225 :
    ltS27_boxOk 10 ⟨7819, 7851, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_226 :
    ltS27_boxOk 10 ⟨7851, 7883, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_227 :
    ltS27_boxOk 10 ⟨7883, 7915, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_228 :
    ltS27_boxOk 10 ⟨7915, 7947, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_229 :
    ltS27_boxOk 10 ⟨7947, 7979, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_230 :
    ltS27_boxOk 10 ⟨7979, 8011, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_231 :
    ltS27_boxOk 10 ⟨8011, 8043, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_232 :
    ltS27_boxOk 10 ⟨8043, 8075, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_233 :
    ltS27_boxOk 10 ⟨8075, 8107, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_234 :
    ltS27_boxOk 10 ⟨8107, 8139, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_235 :
    ltS27_boxOk 10 ⟨8139, 8203, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_236 :
    ltS27_boxOk 10 ⟨8203, 8267, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_237 :
    ltS27_boxOk 10 ⟨8267, 8331, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_238 :
    ltS27_boxOk 10 ⟨8331, 8395, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_239 :
    ltS27_boxOk 10 ⟨8395, 8459, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_240 :
    ltS27_boxOk 10 ⟨8459, 8523, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_241 :
    ltS27_boxOk 10 ⟨8523, 8587, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_242 :
    ltS27_boxOk 10 ⟨8587, 8651, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_243 :
    ltS27_boxOk 10 ⟨8651, 8715, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_244 :
    ltS27_boxOk 10 ⟨8715, 8779, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_245 :
    ltS27_boxOk 10 ⟨8779, 8843, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_246 :
    ltS27_boxOk 10 ⟨8843, 8907, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_247 :
    ltS27_boxOk 10 ⟨8907, 8971, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_248 :
    ltS27_boxOk 10 ⟨8971, 9035, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_249 :
    ltS27_boxOk 10 ⟨9035, 9099, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_250 :
    ltS27_boxOk 10 ⟨9099, 9163, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_251 :
    ltS27_boxOk 10 ⟨9163, 9227, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_252 :
    ltS27_boxOk 10 ⟨9227, 9291, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_253 :
    ltS27_boxOk 10 ⟨9291, 9355, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_254 :
    ltS27_boxOk 10 ⟨9355, 9419, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_255 :
    ltS27_boxOk 10 ⟨9419, 9483, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_256 :
    ltS27_boxOk 10 ⟨9483, 9547, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_257 :
    ltS27_boxOk 10 ⟨9547, 9611, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_258 :
    ltS27_boxOk 10 ⟨9611, 9675, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_259 :
    ltS27_boxOk 10 ⟨9675, 9739, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_260 :
    ltS27_boxOk 10 ⟨9739, 9803, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_261 :
    ltS27_boxOk 10 ⟨9803, 9867, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_262 :
    ltS27_boxOk 10 ⟨9867, 9931, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_263 :
    ltS27_boxOk 10 ⟨9931, 10059, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_264 :
    ltS27_boxOk 10 ⟨10059, 10187, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_265 :
    ltS27_boxOk 10 ⟨10187, 10315, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_266 :
    ltS27_boxOk 10 ⟨10315, 10443, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_267 :
    ltS27_boxOk 10 ⟨10443, 10571, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_268 :
    ltS27_boxOk 10 ⟨10571, 10699, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_269 :
    ltS27_boxOk 10 ⟨10699, 10827, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_270 :
    ltS27_boxOk 10 ⟨10827, 10955, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_271 :
    ltS27_boxOk 10 ⟨10955, 11083, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_272 :
    ltS27_boxOk 10 ⟨11083, 11211, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_273 :
    ltS27_boxOk 10 ⟨11211, 11339, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_274 :
    ltS27_boxOk 10 ⟨11339, 11467, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_275 :
    ltS27_boxOk 10 ⟨11467, 11595, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_276 :
    ltS27_boxOk 10 ⟨11595, 11723, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_277 :
    ltS27_boxOk 10 ⟨11723, 11851, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_278 :
    ltS27_boxOk 10 ⟨11851, 11979, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_279 :
    ltS27_boxOk 10 ⟨11979, 12107, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_280 :
    ltS27_boxOk 10 ⟨12107, 12235, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_281 :
    ltS27_boxOk 10 ⟨12235, 12363, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_282 :
    ltS27_boxOk 10 ⟨12363, 12491, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_283 :
    ltS27_boxOk 10 ⟨12491, 12619, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_284 :
    ltS27_boxOk 10 ⟨12619, 12747, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_285 :
    ltS27_boxOk 10 ⟨12747, 12875, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_286 :
    ltS27_boxOk 10 ⟨12875, 13003, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_287 :
    ltS27_boxOk 10 ⟨13003, 13259, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_288 :
    ltS27_boxOk 10 ⟨13259, 13515, 512, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_289 :
    ltS27_boxOk 10 ⟨13515, 13771, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_290 :
    ltS27_boxOk 10 ⟨13771, 14027, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_291 :
    ltS27_boxOk 10 ⟨14027, 14283, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_292 :
    ltS27_boxOk 10 ⟨14283, 14539, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_293 :
    ltS27_boxOk 10 ⟨14539, 14795, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_294 :
    ltS27_boxOk 10 ⟨14795, 15051, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_295 :
    ltS27_boxOk 10 ⟨15051, 15307, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_296 :
    ltS27_boxOk 10 ⟨15307, 15563, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_297 :
    ltS27_boxOk 10 ⟨15563, 15819, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_298 :
    ltS27_boxOk 10 ⟨15819, 16075, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_299 :
    ltS27_boxOk 10 ⟨16075, 16331, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_300 :
    ltS27_boxOk 10 ⟨16331, 16587, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_301 :
    ltS27_boxOk 10 ⟨16587, 16843, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_302 :
    ltS27_boxOk 10 ⟨16843, 17099, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_303 :
    ltS27_boxOk 10 ⟨17099, 17355, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_304 :
    ltS27_boxOk 10 ⟨17355, 17611, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_305 :
    ltS27_boxOk 10 ⟨17611, 17867, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_306 :
    ltS27_boxOk 10 ⟨17867, 18123, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_307 :
    ltS27_boxOk 10 ⟨18123, 18379, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_308 :
    ltS27_boxOk 10 ⟨18379, 18891, 512, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_309 :
    ltS27_boxOk 10 ⟨18891, 19403, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_310 :
    ltS27_boxOk 10 ⟨19403, 19915, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_311 :
    ltS27_boxOk 10 ⟨19915, 20427, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_312 :
    ltS27_boxOk 10 ⟨20427, 20939, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_313 :
    ltS27_boxOk 10 ⟨20939, 21451, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_314 :
    ltS27_boxOk 10 ⟨21451, 21963, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_315 :
    ltS27_boxOk 10 ⟨21963, 22475, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_316 :
    ltS27_boxOk 10 ⟨22475, 22987, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_317 :
    ltS27_boxOk 10 ⟨22987, 23499, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_318 :
    ltS27_boxOk 10 ⟨23499, 24011, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_319 :
    ltS27_boxOk 10 ⟨24011, 24523, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_320 :
    ltS27_boxOk 10 ⟨24523, 25035, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_321 :
    ltS27_boxOk 10 ⟨25035, 25547, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_322 :
    ltS27_boxOk 10 ⟨25547, 26059, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_323 :
    ltS27_boxOk 10 ⟨26059, 26571, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_324 :
    ltS27_boxOk 10 ⟨26571, 27083, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_325 :
    ltS27_boxOk 10 ⟨27083, 27595, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_326 :
    ltS27_boxOk 10 ⟨27595, 28107, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_327 :
    ltS27_boxOk 10 ⟨28107, 28619, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_328 :
    ltS27_boxOk 10 ⟨28619, 29643, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_329 :
    ltS27_boxOk 10 ⟨29643, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      5743 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      11 1 (ltS27_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_59 <|
  hr
private theorem ltS27_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      6139 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      5743 512 (ltS27_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_119 <|
  hr
private theorem ltS27_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      6747 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      6139 512 (ltS27_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_179 <|
  hr
private theorem ltS27_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      8459 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      6747 512 (ltS27_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_239 <|
  hr
private theorem ltS27_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      16331 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      8459 512 (ltS27_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_299 <|
  hr
private theorem ltS27_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      16331 512 ltS27_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp10_329 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS27_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      10 60 1
      11 1 ltS27_sp10_boxes = true :=
  ltS27_sp10_ok_s0 <|
  ltS27_sp10_ok_s1 <|
  ltS27_sp10_ok_s2 <|
  ltS27_sp10_ok_s3 <|
  ltS27_sp10_ok_s4 <|
  ltS27_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
