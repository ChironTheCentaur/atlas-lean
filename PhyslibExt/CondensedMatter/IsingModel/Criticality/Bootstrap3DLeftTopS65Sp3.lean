/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS65Core

/-!
# Single Spin Chunk 3 for `[0.51650, 0.51680] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS65` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS65_sp8_0 :
    ltS65_boxOk 8 ⟨4608, 4609, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_1 :
    ltS65_boxOk 8 ⟨4609, 4611, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_2 :
    ltS65_boxOk 8 ⟨4611, 4613, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_3 :
    ltS65_boxOk 8 ⟨4613, 4615, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_4 :
    ltS65_boxOk 8 ⟨4615, 4619, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_5 :
    ltS65_boxOk 8 ⟨4619, 4623, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_6 :
    ltS65_boxOk 8 ⟨4623, 4627, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_7 :
    ltS65_boxOk 8 ⟨4627, 4631, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_8 :
    ltS65_boxOk 8 ⟨4631, 4635, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_9 :
    ltS65_boxOk 8 ⟨4635, 4639, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_10 :
    ltS65_boxOk 8 ⟨4639, 4643, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_11 :
    ltS65_boxOk 8 ⟨4643, 4651, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_12 :
    ltS65_boxOk 8 ⟨4651, 4659, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_13 :
    ltS65_boxOk 8 ⟨4659, 4667, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_14 :
    ltS65_boxOk 8 ⟨4667, 4675, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_15 :
    ltS65_boxOk 8 ⟨4675, 4683, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_16 :
    ltS65_boxOk 8 ⟨4683, 4691, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_17 :
    ltS65_boxOk 8 ⟨4691, 4699, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_18 :
    ltS65_boxOk 8 ⟨4699, 4707, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_19 :
    ltS65_boxOk 8 ⟨4707, 4715, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_20 :
    ltS65_boxOk 8 ⟨4715, 4723, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_21 :
    ltS65_boxOk 8 ⟨4723, 4731, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_22 :
    ltS65_boxOk 8 ⟨4731, 4739, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_23 :
    ltS65_boxOk 8 ⟨4739, 4747, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_24 :
    ltS65_boxOk 8 ⟨4747, 4755, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_25 :
    ltS65_boxOk 8 ⟨4755, 4763, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_26 :
    ltS65_boxOk 8 ⟨4763, 4771, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_27 :
    ltS65_boxOk 8 ⟨4771, 4779, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_28 :
    ltS65_boxOk 8 ⟨4779, 4795, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_29 :
    ltS65_boxOk 8 ⟨4795, 4811, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_30 :
    ltS65_boxOk 8 ⟨4811, 4827, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_31 :
    ltS65_boxOk 8 ⟨4827, 4843, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_32 :
    ltS65_boxOk 8 ⟨4843, 4859, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_33 :
    ltS65_boxOk 8 ⟨4859, 4875, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_34 :
    ltS65_boxOk 8 ⟨4875, 4891, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_35 :
    ltS65_boxOk 8 ⟨4891, 4907, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_36 :
    ltS65_boxOk 8 ⟨4907, 4923, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_37 :
    ltS65_boxOk 8 ⟨4923, 4939, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_38 :
    ltS65_boxOk 8 ⟨4939, 4955, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_39 :
    ltS65_boxOk 8 ⟨4955, 4971, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_40 :
    ltS65_boxOk 8 ⟨4971, 4987, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_41 :
    ltS65_boxOk 8 ⟨4987, 5003, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_42 :
    ltS65_boxOk 8 ⟨5003, 5019, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_43 :
    ltS65_boxOk 8 ⟨5019, 5035, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_44 :
    ltS65_boxOk 8 ⟨5035, 5051, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_45 :
    ltS65_boxOk 8 ⟨5051, 5067, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_46 :
    ltS65_boxOk 8 ⟨5067, 5083, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_47 :
    ltS65_boxOk 8 ⟨5083, 5099, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_48 :
    ltS65_boxOk 8 ⟨5099, 5115, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_49 :
    ltS65_boxOk 8 ⟨5115, 5131, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_50 :
    ltS65_boxOk 8 ⟨5131, 5147, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_51 :
    ltS65_boxOk 8 ⟨5147, 5163, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_52 :
    ltS65_boxOk 8 ⟨5163, 5179, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_53 :
    ltS65_boxOk 8 ⟨5179, 5195, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_54 :
    ltS65_boxOk 8 ⟨5195, 5211, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_55 :
    ltS65_boxOk 8 ⟨5211, 5227, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_56 :
    ltS65_boxOk 8 ⟨5227, 5243, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_57 :
    ltS65_boxOk 8 ⟨5243, 5259, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_58 :
    ltS65_boxOk 8 ⟨5259, 5275, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_59 :
    ltS65_boxOk 8 ⟨5275, 5291, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_60 :
    ltS65_boxOk 8 ⟨5291, 5307, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_61 :
    ltS65_boxOk 8 ⟨5307, 5323, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_62 :
    ltS65_boxOk 8 ⟨5323, 5339, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_63 :
    ltS65_boxOk 8 ⟨5339, 5355, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_64 :
    ltS65_boxOk 8 ⟨5355, 5371, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_65 :
    ltS65_boxOk 8 ⟨5371, 5387, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_66 :
    ltS65_boxOk 8 ⟨5387, 5403, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_67 :
    ltS65_boxOk 8 ⟨5403, 5411, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_68 :
    ltS65_boxOk 8 ⟨5411, 5419, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_69 :
    ltS65_boxOk 8 ⟨5419, 5427, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_70 :
    ltS65_boxOk 8 ⟨5427, 5435, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_71 :
    ltS65_boxOk 8 ⟨5435, 5443, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_72 :
    ltS65_boxOk 8 ⟨5443, 5451, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_73 :
    ltS65_boxOk 8 ⟨5451, 5459, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_74 :
    ltS65_boxOk 8 ⟨5459, 5467, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_75 :
    ltS65_boxOk 8 ⟨5467, 5475, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_76 :
    ltS65_boxOk 8 ⟨5475, 5483, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_77 :
    ltS65_boxOk 8 ⟨5483, 5491, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_78 :
    ltS65_boxOk 8 ⟨5491, 5499, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_79 :
    ltS65_boxOk 8 ⟨5499, 5507, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_80 :
    ltS65_boxOk 8 ⟨5507, 5515, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_81 :
    ltS65_boxOk 8 ⟨5515, 5523, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_82 :
    ltS65_boxOk 8 ⟨5523, 5531, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_83 :
    ltS65_boxOk 8 ⟨5531, 5539, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_84 :
    ltS65_boxOk 8 ⟨5539, 5547, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_85 :
    ltS65_boxOk 8 ⟨5547, 5555, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_86 :
    ltS65_boxOk 8 ⟨5555, 5563, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_87 :
    ltS65_boxOk 8 ⟨5563, 5571, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_88 :
    ltS65_boxOk 8 ⟨5571, 5575, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_89 :
    ltS65_boxOk 8 ⟨5575, 5579, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_90 :
    ltS65_boxOk 8 ⟨5579, 5583, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_91 :
    ltS65_boxOk 8 ⟨5583, 5587, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_92 :
    ltS65_boxOk 8 ⟨5587, 5591, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_93 :
    ltS65_boxOk 8 ⟨5591, 5595, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_94 :
    ltS65_boxOk 8 ⟨5595, 5599, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_95 :
    ltS65_boxOk 8 ⟨5599, 5603, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_96 :
    ltS65_boxOk 8 ⟨5603, 5607, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_97 :
    ltS65_boxOk 8 ⟨5607, 5611, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_98 :
    ltS65_boxOk 8 ⟨5611, 5615, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_99 :
    ltS65_boxOk 8 ⟨5615, 5619, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_100 :
    ltS65_boxOk 8 ⟨5619, 5623, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_101 :
    ltS65_boxOk 8 ⟨5623, 5627, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_102 :
    ltS65_boxOk 8 ⟨5627, 5631, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_103 :
    ltS65_boxOk 8 ⟨5631, 5635, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_104 :
    ltS65_boxOk 8 ⟨5635, 5639, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_105 :
    ltS65_boxOk 8 ⟨5639, 5643, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_106 :
    ltS65_boxOk 8 ⟨5643, 5647, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_107 :
    ltS65_boxOk 8 ⟨5647, 5651, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_108 :
    ltS65_boxOk 8 ⟨5651, 5655, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_109 :
    ltS65_boxOk 8 ⟨5655, 5659, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_110 :
    ltS65_boxOk 8 ⟨5659, 5663, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_111 :
    ltS65_boxOk 8 ⟨5663, 5667, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_112 :
    ltS65_boxOk 8 ⟨5667, 5671, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_113 :
    ltS65_boxOk 8 ⟨5671, 5675, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_114 :
    ltS65_boxOk 8 ⟨5675, 5679, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_115 :
    ltS65_boxOk 8 ⟨5679, 5683, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_116 :
    ltS65_boxOk 8 ⟨5683, 5691, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_117 :
    ltS65_boxOk 8 ⟨5691, 5699, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_118 :
    ltS65_boxOk 8 ⟨5699, 5707, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_119 :
    ltS65_boxOk 8 ⟨5707, 5715, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_120 :
    ltS65_boxOk 8 ⟨5715, 5723, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_121 :
    ltS65_boxOk 8 ⟨5723, 5731, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_122 :
    ltS65_boxOk 8 ⟨5731, 5739, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_123 :
    ltS65_boxOk 8 ⟨5739, 5747, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_124 :
    ltS65_boxOk 8 ⟨5747, 5755, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_125 :
    ltS65_boxOk 8 ⟨5755, 5763, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_126 :
    ltS65_boxOk 8 ⟨5763, 5771, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_127 :
    ltS65_boxOk 8 ⟨5771, 5779, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_128 :
    ltS65_boxOk 8 ⟨5779, 5787, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_129 :
    ltS65_boxOk 8 ⟨5787, 5795, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_130 :
    ltS65_boxOk 8 ⟨5795, 5811, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_131 :
    ltS65_boxOk 8 ⟨5811, 5827, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_132 :
    ltS65_boxOk 8 ⟨5827, 5843, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_133 :
    ltS65_boxOk 8 ⟨5843, 5859, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_134 :
    ltS65_boxOk 8 ⟨5859, 5875, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_135 :
    ltS65_boxOk 8 ⟨5875, 5891, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_136 :
    ltS65_boxOk 8 ⟨5891, 5907, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_137 :
    ltS65_boxOk 8 ⟨5907, 5923, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_138 :
    ltS65_boxOk 8 ⟨5923, 5939, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_139 :
    ltS65_boxOk 8 ⟨5939, 5955, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_140 :
    ltS65_boxOk 8 ⟨5955, 5971, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_141 :
    ltS65_boxOk 8 ⟨5971, 5987, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_142 :
    ltS65_boxOk 8 ⟨5987, 6003, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_143 :
    ltS65_boxOk 8 ⟨6003, 6019, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_144 :
    ltS65_boxOk 8 ⟨6019, 6035, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_145 :
    ltS65_boxOk 8 ⟨6035, 6051, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_146 :
    ltS65_boxOk 8 ⟨6051, 6083, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_147 :
    ltS65_boxOk 8 ⟨6083, 6115, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_148 :
    ltS65_boxOk 8 ⟨6115, 6147, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_149 :
    ltS65_boxOk 8 ⟨6147, 6179, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_150 :
    ltS65_boxOk 8 ⟨6179, 6211, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_151 :
    ltS65_boxOk 8 ⟨6211, 6243, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_152 :
    ltS65_boxOk 8 ⟨6243, 6275, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_153 :
    ltS65_boxOk 8 ⟨6275, 6307, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_154 :
    ltS65_boxOk 8 ⟨6307, 6339, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_155 :
    ltS65_boxOk 8 ⟨6339, 6371, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_156 :
    ltS65_boxOk 8 ⟨6371, 6403, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_157 :
    ltS65_boxOk 8 ⟨6403, 6435, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_158 :
    ltS65_boxOk 8 ⟨6435, 6467, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_159 :
    ltS65_boxOk 8 ⟨6467, 6499, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_160 :
    ltS65_boxOk 8 ⟨6499, 6531, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_161 :
    ltS65_boxOk 8 ⟨6531, 6563, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_162 :
    ltS65_boxOk 8 ⟨6563, 6627, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_163 :
    ltS65_boxOk 8 ⟨6627, 6691, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_164 :
    ltS65_boxOk 8 ⟨6691, 6755, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_165 :
    ltS65_boxOk 8 ⟨6755, 6819, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_166 :
    ltS65_boxOk 8 ⟨6819, 6883, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_167 :
    ltS65_boxOk 8 ⟨6883, 6947, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_168 :
    ltS65_boxOk 8 ⟨6947, 7011, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_169 :
    ltS65_boxOk 8 ⟨7011, 7075, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_170 :
    ltS65_boxOk 8 ⟨7075, 7139, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_171 :
    ltS65_boxOk 8 ⟨7139, 7203, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_172 :
    ltS65_boxOk 8 ⟨7203, 7267, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_173 :
    ltS65_boxOk 8 ⟨7267, 7331, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_174 :
    ltS65_boxOk 8 ⟨7331, 7395, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_175 :
    ltS65_boxOk 8 ⟨7395, 7459, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_176 :
    ltS65_boxOk 8 ⟨7459, 7523, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_177 :
    ltS65_boxOk 8 ⟨7523, 7587, 512, 23, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_178 :
    ltS65_boxOk 8 ⟨7587, 7715, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_179 :
    ltS65_boxOk 8 ⟨7715, 7843, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_180 :
    ltS65_boxOk 8 ⟨7843, 7971, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_181 :
    ltS65_boxOk 8 ⟨7971, 8099, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_182 :
    ltS65_boxOk 8 ⟨8099, 8227, 512, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_183 :
    ltS65_boxOk 8 ⟨8227, 8355, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_184 :
    ltS65_boxOk 8 ⟨8355, 8483, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_185 :
    ltS65_boxOk 8 ⟨8483, 8611, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_186 :
    ltS65_boxOk 8 ⟨8611, 8739, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_187 :
    ltS65_boxOk 8 ⟨8739, 8867, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_188 :
    ltS65_boxOk 8 ⟨8867, 8995, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_189 :
    ltS65_boxOk 8 ⟨8995, 9123, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_190 :
    ltS65_boxOk 8 ⟨9123, 9251, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_191 :
    ltS65_boxOk 8 ⟨9251, 9379, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_192 :
    ltS65_boxOk 8 ⟨9379, 9507, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_193 :
    ltS65_boxOk 8 ⟨9507, 9763, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_194 :
    ltS65_boxOk 8 ⟨9763, 10019, 512, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_195 :
    ltS65_boxOk 8 ⟨10019, 10275, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_196 :
    ltS65_boxOk 8 ⟨10275, 10531, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_197 :
    ltS65_boxOk 8 ⟨10531, 10787, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_198 :
    ltS65_boxOk 8 ⟨10787, 11043, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_199 :
    ltS65_boxOk 8 ⟨11043, 11299, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_200 :
    ltS65_boxOk 8 ⟨11299, 11555, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_201 :
    ltS65_boxOk 8 ⟨11555, 11811, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_202 :
    ltS65_boxOk 8 ⟨11811, 12067, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_203 :
    ltS65_boxOk 8 ⟨12067, 12323, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_204 :
    ltS65_boxOk 8 ⟨12323, 12579, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_205 :
    ltS65_boxOk 8 ⟨12579, 12835, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_206 :
    ltS65_boxOk 8 ⟨12835, 13091, 512, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_207 :
    ltS65_boxOk 8 ⟨13091, 13603, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_208 :
    ltS65_boxOk 8 ⟨13603, 14115, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_209 :
    ltS65_boxOk 8 ⟨14115, 14627, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_210 :
    ltS65_boxOk 8 ⟨14627, 15139, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_211 :
    ltS65_boxOk 8 ⟨15139, 15651, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_212 :
    ltS65_boxOk 8 ⟨15651, 16163, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_213 :
    ltS65_boxOk 8 ⟨16163, 16675, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_214 :
    ltS65_boxOk 8 ⟨16675, 17187, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_215 :
    ltS65_boxOk 8 ⟨17187, 17699, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_216 :
    ltS65_boxOk 8 ⟨17699, 18211, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_217 :
    ltS65_boxOk 8 ⟨18211, 18723, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_218 :
    ltS65_boxOk 8 ⟨18723, 19235, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_219 :
    ltS65_boxOk 8 ⟨19235, 19747, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_220 :
    ltS65_boxOk 8 ⟨19747, 20259, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_221 :
    ltS65_boxOk 8 ⟨20259, 21283, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_222 :
    ltS65_boxOk 8 ⟨21283, 22307, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_223 :
    ltS65_boxOk 8 ⟨22307, 23331, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_224 :
    ltS65_boxOk 8 ⟨23331, 24355, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_225 :
    ltS65_boxOk 8 ⟨24355, 25379, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_226 :
    ltS65_boxOk 8 ⟨25379, 26403, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_227 :
    ltS65_boxOk 8 ⟨26403, 27427, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_228 :
    ltS65_boxOk 8 ⟨27427, 28451, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_229 :
    ltS65_boxOk 8 ⟨28451, 29475, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_230 :
    ltS65_boxOk 8 ⟨29475, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp8_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      8 60 1
      5291 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      8 60 1
      9 1 (ltS65_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_59 <|
  hr
private theorem ltS65_sp8_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      8 60 1
      5715 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      8 60 1
      5291 512 (ltS65_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_119 <|
  hr
private theorem ltS65_sp8_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      8 60 1
      7843 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      8 60 1
      5715 512 (ltS65_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_179 <|
  hr
private theorem ltS65_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      8 60 1
      7843 512 ltS65_sp8_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp8_230 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS65_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      8 60 1
      9 1 ltS65_sp8_boxes = true :=
  ltS65_sp8_ok_s0 <|
  ltS65_sp8_ok_s1 <|
  ltS65_sp8_ok_s2 <|
  ltS65_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
