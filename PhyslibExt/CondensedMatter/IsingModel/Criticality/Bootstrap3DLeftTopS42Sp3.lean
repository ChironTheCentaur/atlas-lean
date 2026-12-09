/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS42Core

/-!
# Single Spin Chunk 3 for `[0.51050, 0.51125] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS42` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS42_sp8_0 :
    ltS42_boxOk 8 ⟨4608, 4609, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_1 :
    ltS42_boxOk 8 ⟨4609, 4611, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_2 :
    ltS42_boxOk 8 ⟨4611, 4615, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_3 :
    ltS42_boxOk 8 ⟨4615, 4619, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_4 :
    ltS42_boxOk 8 ⟨4619, 4627, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_5 :
    ltS42_boxOk 8 ⟨4627, 4635, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_6 :
    ltS42_boxOk 8 ⟨4635, 4643, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_7 :
    ltS42_boxOk 8 ⟨4643, 4651, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_8 :
    ltS42_boxOk 8 ⟨4651, 4659, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_9 :
    ltS42_boxOk 8 ⟨4659, 4667, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_10 :
    ltS42_boxOk 8 ⟨4667, 4675, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_11 :
    ltS42_boxOk 8 ⟨4675, 4683, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_12 :
    ltS42_boxOk 8 ⟨4683, 4691, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_13 :
    ltS42_boxOk 8 ⟨4691, 4707, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_14 :
    ltS42_boxOk 8 ⟨4707, 4723, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_15 :
    ltS42_boxOk 8 ⟨4723, 4739, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_16 :
    ltS42_boxOk 8 ⟨4739, 4755, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_17 :
    ltS42_boxOk 8 ⟨4755, 4771, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_18 :
    ltS42_boxOk 8 ⟨4771, 4787, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_19 :
    ltS42_boxOk 8 ⟨4787, 4803, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_20 :
    ltS42_boxOk 8 ⟨4803, 4819, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_21 :
    ltS42_boxOk 8 ⟨4819, 4835, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_22 :
    ltS42_boxOk 8 ⟨4835, 4851, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_23 :
    ltS42_boxOk 8 ⟨4851, 4867, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_24 :
    ltS42_boxOk 8 ⟨4867, 4883, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_25 :
    ltS42_boxOk 8 ⟨4883, 4899, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_26 :
    ltS42_boxOk 8 ⟨4899, 4915, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_27 :
    ltS42_boxOk 8 ⟨4915, 4931, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_28 :
    ltS42_boxOk 8 ⟨4931, 4947, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_29 :
    ltS42_boxOk 8 ⟨4947, 4963, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_30 :
    ltS42_boxOk 8 ⟨4963, 4979, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_31 :
    ltS42_boxOk 8 ⟨4979, 4995, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_32 :
    ltS42_boxOk 8 ⟨4995, 5011, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_33 :
    ltS42_boxOk 8 ⟨5011, 5027, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_34 :
    ltS42_boxOk 8 ⟨5027, 5043, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_35 :
    ltS42_boxOk 8 ⟨5043, 5059, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_36 :
    ltS42_boxOk 8 ⟨5059, 5075, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_37 :
    ltS42_boxOk 8 ⟨5075, 5091, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_38 :
    ltS42_boxOk 8 ⟨5091, 5107, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_39 :
    ltS42_boxOk 8 ⟨5107, 5123, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_40 :
    ltS42_boxOk 8 ⟨5123, 5139, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_41 :
    ltS42_boxOk 8 ⟨5139, 5155, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_42 :
    ltS42_boxOk 8 ⟨5155, 5171, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_43 :
    ltS42_boxOk 8 ⟨5171, 5187, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_44 :
    ltS42_boxOk 8 ⟨5187, 5203, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_45 :
    ltS42_boxOk 8 ⟨5203, 5219, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_46 :
    ltS42_boxOk 8 ⟨5219, 5235, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_47 :
    ltS42_boxOk 8 ⟨5235, 5251, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_48 :
    ltS42_boxOk 8 ⟨5251, 5267, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_49 :
    ltS42_boxOk 8 ⟨5267, 5283, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_50 :
    ltS42_boxOk 8 ⟨5283, 5299, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_51 :
    ltS42_boxOk 8 ⟨5299, 5315, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_52 :
    ltS42_boxOk 8 ⟨5315, 5331, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_53 :
    ltS42_boxOk 8 ⟨5331, 5347, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_54 :
    ltS42_boxOk 8 ⟨5347, 5363, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_55 :
    ltS42_boxOk 8 ⟨5363, 5379, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_56 :
    ltS42_boxOk 8 ⟨5379, 5395, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_57 :
    ltS42_boxOk 8 ⟨5395, 5411, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_58 :
    ltS42_boxOk 8 ⟨5411, 5427, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_59 :
    ltS42_boxOk 8 ⟨5427, 5443, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_60 :
    ltS42_boxOk 8 ⟨5443, 5459, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_61 :
    ltS42_boxOk 8 ⟨5459, 5475, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_62 :
    ltS42_boxOk 8 ⟨5475, 5491, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_63 :
    ltS42_boxOk 8 ⟨5491, 5507, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_64 :
    ltS42_boxOk 8 ⟨5507, 5523, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_65 :
    ltS42_boxOk 8 ⟨5523, 5539, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_66 :
    ltS42_boxOk 8 ⟨5539, 5555, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_67 :
    ltS42_boxOk 8 ⟨5555, 5571, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_68 :
    ltS42_boxOk 8 ⟨5571, 5587, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_69 :
    ltS42_boxOk 8 ⟨5587, 5603, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_70 :
    ltS42_boxOk 8 ⟨5603, 5619, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_71 :
    ltS42_boxOk 8 ⟨5619, 5635, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_72 :
    ltS42_boxOk 8 ⟨5635, 5651, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_73 :
    ltS42_boxOk 8 ⟨5651, 5667, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_74 :
    ltS42_boxOk 8 ⟨5667, 5683, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_75 :
    ltS42_boxOk 8 ⟨5683, 5699, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_76 :
    ltS42_boxOk 8 ⟨5699, 5715, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_77 :
    ltS42_boxOk 8 ⟨5715, 5731, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_78 :
    ltS42_boxOk 8 ⟨5731, 5747, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_79 :
    ltS42_boxOk 8 ⟨5747, 5763, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_80 :
    ltS42_boxOk 8 ⟨5763, 5779, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_81 :
    ltS42_boxOk 8 ⟨5779, 5795, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_82 :
    ltS42_boxOk 8 ⟨5795, 5811, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_83 :
    ltS42_boxOk 8 ⟨5811, 5827, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_84 :
    ltS42_boxOk 8 ⟨5827, 5843, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_85 :
    ltS42_boxOk 8 ⟨5843, 5859, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_86 :
    ltS42_boxOk 8 ⟨5859, 5875, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_87 :
    ltS42_boxOk 8 ⟨5875, 5891, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_88 :
    ltS42_boxOk 8 ⟨5891, 5907, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_89 :
    ltS42_boxOk 8 ⟨5907, 5923, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_90 :
    ltS42_boxOk 8 ⟨5923, 5939, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_91 :
    ltS42_boxOk 8 ⟨5939, 5955, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_92 :
    ltS42_boxOk 8 ⟨5955, 5971, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_93 :
    ltS42_boxOk 8 ⟨5971, 6003, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_94 :
    ltS42_boxOk 8 ⟨6003, 6035, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_95 :
    ltS42_boxOk 8 ⟨6035, 6067, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_96 :
    ltS42_boxOk 8 ⟨6067, 6099, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_97 :
    ltS42_boxOk 8 ⟨6099, 6131, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_98 :
    ltS42_boxOk 8 ⟨6131, 6163, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_99 :
    ltS42_boxOk 8 ⟨6163, 6195, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_100 :
    ltS42_boxOk 8 ⟨6195, 6227, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_101 :
    ltS42_boxOk 8 ⟨6227, 6259, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_102 :
    ltS42_boxOk 8 ⟨6259, 6291, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_103 :
    ltS42_boxOk 8 ⟨6291, 6323, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_104 :
    ltS42_boxOk 8 ⟨6323, 6355, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_105 :
    ltS42_boxOk 8 ⟨6355, 6387, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_106 :
    ltS42_boxOk 8 ⟨6387, 6419, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_107 :
    ltS42_boxOk 8 ⟨6419, 6451, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_108 :
    ltS42_boxOk 8 ⟨6451, 6483, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_109 :
    ltS42_boxOk 8 ⟨6483, 6547, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_110 :
    ltS42_boxOk 8 ⟨6547, 6611, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_111 :
    ltS42_boxOk 8 ⟨6611, 6675, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_112 :
    ltS42_boxOk 8 ⟨6675, 6739, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_113 :
    ltS42_boxOk 8 ⟨6739, 6803, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_114 :
    ltS42_boxOk 8 ⟨6803, 6867, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_115 :
    ltS42_boxOk 8 ⟨6867, 6931, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_116 :
    ltS42_boxOk 8 ⟨6931, 6995, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_117 :
    ltS42_boxOk 8 ⟨6995, 7059, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_118 :
    ltS42_boxOk 8 ⟨7059, 7123, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_119 :
    ltS42_boxOk 8 ⟨7123, 7187, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_120 :
    ltS42_boxOk 8 ⟨7187, 7251, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_121 :
    ltS42_boxOk 8 ⟨7251, 7315, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_122 :
    ltS42_boxOk 8 ⟨7315, 7379, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_123 :
    ltS42_boxOk 8 ⟨7379, 7507, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_124 :
    ltS42_boxOk 8 ⟨7507, 7635, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_125 :
    ltS42_boxOk 8 ⟨7635, 7763, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_126 :
    ltS42_boxOk 8 ⟨7763, 7891, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_127 :
    ltS42_boxOk 8 ⟨7891, 8019, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_128 :
    ltS42_boxOk 8 ⟨8019, 8147, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_129 :
    ltS42_boxOk 8 ⟨8147, 8275, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_130 :
    ltS42_boxOk 8 ⟨8275, 8403, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_131 :
    ltS42_boxOk 8 ⟨8403, 8531, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_132 :
    ltS42_boxOk 8 ⟨8531, 8659, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_133 :
    ltS42_boxOk 8 ⟨8659, 8787, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_134 :
    ltS42_boxOk 8 ⟨8787, 8915, 512, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_135 :
    ltS42_boxOk 8 ⟨8915, 9043, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_136 :
    ltS42_boxOk 8 ⟨9043, 9299, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_137 :
    ltS42_boxOk 8 ⟨9299, 9555, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_138 :
    ltS42_boxOk 8 ⟨9555, 9811, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_139 :
    ltS42_boxOk 8 ⟨9811, 10067, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_140 :
    ltS42_boxOk 8 ⟨10067, 10323, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_141 :
    ltS42_boxOk 8 ⟨10323, 10579, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_142 :
    ltS42_boxOk 8 ⟨10579, 10835, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_143 :
    ltS42_boxOk 8 ⟨10835, 11091, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_144 :
    ltS42_boxOk 8 ⟨11091, 11347, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_145 :
    ltS42_boxOk 8 ⟨11347, 11603, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_146 :
    ltS42_boxOk 8 ⟨11603, 11859, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_147 :
    ltS42_boxOk 8 ⟨11859, 12115, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_148 :
    ltS42_boxOk 8 ⟨12115, 12627, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_149 :
    ltS42_boxOk 8 ⟨12627, 13139, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_150 :
    ltS42_boxOk 8 ⟨13139, 13651, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_151 :
    ltS42_boxOk 8 ⟨13651, 14163, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_152 :
    ltS42_boxOk 8 ⟨14163, 14675, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_153 :
    ltS42_boxOk 8 ⟨14675, 15187, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_154 :
    ltS42_boxOk 8 ⟨15187, 15699, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_155 :
    ltS42_boxOk 8 ⟨15699, 16211, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_156 :
    ltS42_boxOk 8 ⟨16211, 16723, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_157 :
    ltS42_boxOk 8 ⟨16723, 17235, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_158 :
    ltS42_boxOk 8 ⟨17235, 17747, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_159 :
    ltS42_boxOk 8 ⟨17747, 18259, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_160 :
    ltS42_boxOk 8 ⟨18259, 19283, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_161 :
    ltS42_boxOk 8 ⟨19283, 20307, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_162 :
    ltS42_boxOk 8 ⟨20307, 21331, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_163 :
    ltS42_boxOk 8 ⟨21331, 22355, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_164 :
    ltS42_boxOk 8 ⟨22355, 23379, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_165 :
    ltS42_boxOk 8 ⟨23379, 24403, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_166 :
    ltS42_boxOk 8 ⟨24403, 25427, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_167 :
    ltS42_boxOk 8 ⟨25427, 26451, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_168 :
    ltS42_boxOk 8 ⟨26451, 27475, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_169 :
    ltS42_boxOk 8 ⟨27475, 28499, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_170 :
    ltS42_boxOk 8 ⟨28499, 29523, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_171 :
    ltS42_boxOk 8 ⟨29523, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      8 60 1
      5443 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      8 60 1
      9 1 (ltS42_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_59 <|
  hr
private theorem ltS42_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      8 60 1
      7187 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      8 60 1
      5443 512 (ltS42_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_119 <|
  hr
private theorem ltS42_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      8 60 1
      7187 512 ltS42_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp8_171 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS42_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      8 60 1
      9 1 ltS42_sp8_boxes = true :=
  ltS42_sp8_ok_s0 <|
  ltS42_sp8_ok_s1 <|
  ltS42_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
