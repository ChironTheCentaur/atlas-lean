/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS55Core

/-!
# Single Spin Chunk 3 for `[0.51450, 0.51485] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS55` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS55_sp8_0 :
    ltS55_boxOk 8 ⟨4608, 4609, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_1 :
    ltS55_boxOk 8 ⟨4609, 4611, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_2 :
    ltS55_boxOk 8 ⟨4611, 4615, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_3 :
    ltS55_boxOk 8 ⟨4615, 4619, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_4 :
    ltS55_boxOk 8 ⟨4619, 4623, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_5 :
    ltS55_boxOk 8 ⟨4623, 4627, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_6 :
    ltS55_boxOk 8 ⟨4627, 4635, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_7 :
    ltS55_boxOk 8 ⟨4635, 4643, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_8 :
    ltS55_boxOk 8 ⟨4643, 4651, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_9 :
    ltS55_boxOk 8 ⟨4651, 4659, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_10 :
    ltS55_boxOk 8 ⟨4659, 4667, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_11 :
    ltS55_boxOk 8 ⟨4667, 4675, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_12 :
    ltS55_boxOk 8 ⟨4675, 4683, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_13 :
    ltS55_boxOk 8 ⟨4683, 4691, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_14 :
    ltS55_boxOk 8 ⟨4691, 4699, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_15 :
    ltS55_boxOk 8 ⟨4699, 4707, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_16 :
    ltS55_boxOk 8 ⟨4707, 4715, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_17 :
    ltS55_boxOk 8 ⟨4715, 4731, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_18 :
    ltS55_boxOk 8 ⟨4731, 4747, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_19 :
    ltS55_boxOk 8 ⟨4747, 4763, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_20 :
    ltS55_boxOk 8 ⟨4763, 4779, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_21 :
    ltS55_boxOk 8 ⟨4779, 4795, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_22 :
    ltS55_boxOk 8 ⟨4795, 4811, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_23 :
    ltS55_boxOk 8 ⟨4811, 4827, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_24 :
    ltS55_boxOk 8 ⟨4827, 4843, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_25 :
    ltS55_boxOk 8 ⟨4843, 4859, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_26 :
    ltS55_boxOk 8 ⟨4859, 4875, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_27 :
    ltS55_boxOk 8 ⟨4875, 4891, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_28 :
    ltS55_boxOk 8 ⟨4891, 4907, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_29 :
    ltS55_boxOk 8 ⟨4907, 4923, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_30 :
    ltS55_boxOk 8 ⟨4923, 4939, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_31 :
    ltS55_boxOk 8 ⟨4939, 4955, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_32 :
    ltS55_boxOk 8 ⟨4955, 4971, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_33 :
    ltS55_boxOk 8 ⟨4971, 4987, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_34 :
    ltS55_boxOk 8 ⟨4987, 5003, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_35 :
    ltS55_boxOk 8 ⟨5003, 5019, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_36 :
    ltS55_boxOk 8 ⟨5019, 5035, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_37 :
    ltS55_boxOk 8 ⟨5035, 5051, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_38 :
    ltS55_boxOk 8 ⟨5051, 5067, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_39 :
    ltS55_boxOk 8 ⟨5067, 5083, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_40 :
    ltS55_boxOk 8 ⟨5083, 5099, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_41 :
    ltS55_boxOk 8 ⟨5099, 5115, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_42 :
    ltS55_boxOk 8 ⟨5115, 5131, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_43 :
    ltS55_boxOk 8 ⟨5131, 5147, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_44 :
    ltS55_boxOk 8 ⟨5147, 5163, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_45 :
    ltS55_boxOk 8 ⟨5163, 5179, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_46 :
    ltS55_boxOk 8 ⟨5179, 5195, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_47 :
    ltS55_boxOk 8 ⟨5195, 5211, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_48 :
    ltS55_boxOk 8 ⟨5211, 5227, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_49 :
    ltS55_boxOk 8 ⟨5227, 5243, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_50 :
    ltS55_boxOk 8 ⟨5243, 5259, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_51 :
    ltS55_boxOk 8 ⟨5259, 5275, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_52 :
    ltS55_boxOk 8 ⟨5275, 5291, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_53 :
    ltS55_boxOk 8 ⟨5291, 5307, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_54 :
    ltS55_boxOk 8 ⟨5307, 5323, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_55 :
    ltS55_boxOk 8 ⟨5323, 5339, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_56 :
    ltS55_boxOk 8 ⟨5339, 5355, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_57 :
    ltS55_boxOk 8 ⟨5355, 5371, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_58 :
    ltS55_boxOk 8 ⟨5371, 5387, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_59 :
    ltS55_boxOk 8 ⟨5387, 5403, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_60 :
    ltS55_boxOk 8 ⟨5403, 5419, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_61 :
    ltS55_boxOk 8 ⟨5419, 5435, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_62 :
    ltS55_boxOk 8 ⟨5435, 5451, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_63 :
    ltS55_boxOk 8 ⟨5451, 5467, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_64 :
    ltS55_boxOk 8 ⟨5467, 5483, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_65 :
    ltS55_boxOk 8 ⟨5483, 5499, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_66 :
    ltS55_boxOk 8 ⟨5499, 5515, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_67 :
    ltS55_boxOk 8 ⟨5515, 5531, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_68 :
    ltS55_boxOk 8 ⟨5531, 5539, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_69 :
    ltS55_boxOk 8 ⟨5539, 5547, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_70 :
    ltS55_boxOk 8 ⟨5547, 5555, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_71 :
    ltS55_boxOk 8 ⟨5555, 5563, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_72 :
    ltS55_boxOk 8 ⟨5563, 5571, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_73 :
    ltS55_boxOk 8 ⟨5571, 5579, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_74 :
    ltS55_boxOk 8 ⟨5579, 5587, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_75 :
    ltS55_boxOk 8 ⟨5587, 5595, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_76 :
    ltS55_boxOk 8 ⟨5595, 5603, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_77 :
    ltS55_boxOk 8 ⟨5603, 5611, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_78 :
    ltS55_boxOk 8 ⟨5611, 5619, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_79 :
    ltS55_boxOk 8 ⟨5619, 5627, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_80 :
    ltS55_boxOk 8 ⟨5627, 5635, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_81 :
    ltS55_boxOk 8 ⟨5635, 5643, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_82 :
    ltS55_boxOk 8 ⟨5643, 5651, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_83 :
    ltS55_boxOk 8 ⟨5651, 5659, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_84 :
    ltS55_boxOk 8 ⟨5659, 5667, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_85 :
    ltS55_boxOk 8 ⟨5667, 5675, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_86 :
    ltS55_boxOk 8 ⟨5675, 5683, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_87 :
    ltS55_boxOk 8 ⟨5683, 5691, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_88 :
    ltS55_boxOk 8 ⟨5691, 5699, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_89 :
    ltS55_boxOk 8 ⟨5699, 5707, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_90 :
    ltS55_boxOk 8 ⟨5707, 5715, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_91 :
    ltS55_boxOk 8 ⟨5715, 5723, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_92 :
    ltS55_boxOk 8 ⟨5723, 5739, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_93 :
    ltS55_boxOk 8 ⟨5739, 5755, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_94 :
    ltS55_boxOk 8 ⟨5755, 5771, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_95 :
    ltS55_boxOk 8 ⟨5771, 5787, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_96 :
    ltS55_boxOk 8 ⟨5787, 5803, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_97 :
    ltS55_boxOk 8 ⟨5803, 5819, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_98 :
    ltS55_boxOk 8 ⟨5819, 5835, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_99 :
    ltS55_boxOk 8 ⟨5835, 5851, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_100 :
    ltS55_boxOk 8 ⟨5851, 5867, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_101 :
    ltS55_boxOk 8 ⟨5867, 5883, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_102 :
    ltS55_boxOk 8 ⟨5883, 5899, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_103 :
    ltS55_boxOk 8 ⟨5899, 5915, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_104 :
    ltS55_boxOk 8 ⟨5915, 5931, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_105 :
    ltS55_boxOk 8 ⟨5931, 5947, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_106 :
    ltS55_boxOk 8 ⟨5947, 5963, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_107 :
    ltS55_boxOk 8 ⟨5963, 5979, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_108 :
    ltS55_boxOk 8 ⟨5979, 6011, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_109 :
    ltS55_boxOk 8 ⟨6011, 6043, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_110 :
    ltS55_boxOk 8 ⟨6043, 6075, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_111 :
    ltS55_boxOk 8 ⟨6075, 6107, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_112 :
    ltS55_boxOk 8 ⟨6107, 6139, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_113 :
    ltS55_boxOk 8 ⟨6139, 6171, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_114 :
    ltS55_boxOk 8 ⟨6171, 6203, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_115 :
    ltS55_boxOk 8 ⟨6203, 6235, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_116 :
    ltS55_boxOk 8 ⟨6235, 6267, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_117 :
    ltS55_boxOk 8 ⟨6267, 6299, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_118 :
    ltS55_boxOk 8 ⟨6299, 6331, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_119 :
    ltS55_boxOk 8 ⟨6331, 6363, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_120 :
    ltS55_boxOk 8 ⟨6363, 6395, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_121 :
    ltS55_boxOk 8 ⟨6395, 6427, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_122 :
    ltS55_boxOk 8 ⟨6427, 6459, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_123 :
    ltS55_boxOk 8 ⟨6459, 6523, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_124 :
    ltS55_boxOk 8 ⟨6523, 6587, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_125 :
    ltS55_boxOk 8 ⟨6587, 6651, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_126 :
    ltS55_boxOk 8 ⟨6651, 6715, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_127 :
    ltS55_boxOk 8 ⟨6715, 6779, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_128 :
    ltS55_boxOk 8 ⟨6779, 6843, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_129 :
    ltS55_boxOk 8 ⟨6843, 6907, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_130 :
    ltS55_boxOk 8 ⟨6907, 6971, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_131 :
    ltS55_boxOk 8 ⟨6971, 7035, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_132 :
    ltS55_boxOk 8 ⟨7035, 7099, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_133 :
    ltS55_boxOk 8 ⟨7099, 7163, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_134 :
    ltS55_boxOk 8 ⟨7163, 7227, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_135 :
    ltS55_boxOk 8 ⟨7227, 7291, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_136 :
    ltS55_boxOk 8 ⟨7291, 7419, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_137 :
    ltS55_boxOk 8 ⟨7419, 7547, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_138 :
    ltS55_boxOk 8 ⟨7547, 7675, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_139 :
    ltS55_boxOk 8 ⟨7675, 7803, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_140 :
    ltS55_boxOk 8 ⟨7803, 7931, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_141 :
    ltS55_boxOk 8 ⟨7931, 8059, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_142 :
    ltS55_boxOk 8 ⟨8059, 8187, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_143 :
    ltS55_boxOk 8 ⟨8187, 8315, 512, 23, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_144 :
    ltS55_boxOk 8 ⟨8315, 8443, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_145 :
    ltS55_boxOk 8 ⟨8443, 8571, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_146 :
    ltS55_boxOk 8 ⟨8571, 8699, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_147 :
    ltS55_boxOk 8 ⟨8699, 8827, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_148 :
    ltS55_boxOk 8 ⟨8827, 8955, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_149 :
    ltS55_boxOk 8 ⟨8955, 9211, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_150 :
    ltS55_boxOk 8 ⟨9211, 9467, 512, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_151 :
    ltS55_boxOk 8 ⟨9467, 9723, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_152 :
    ltS55_boxOk 8 ⟨9723, 9979, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_153 :
    ltS55_boxOk 8 ⟨9979, 10235, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_154 :
    ltS55_boxOk 8 ⟨10235, 10491, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_155 :
    ltS55_boxOk 8 ⟨10491, 10747, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_156 :
    ltS55_boxOk 8 ⟨10747, 11003, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_157 :
    ltS55_boxOk 8 ⟨11003, 11259, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_158 :
    ltS55_boxOk 8 ⟨11259, 11515, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_159 :
    ltS55_boxOk 8 ⟨11515, 11771, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_160 :
    ltS55_boxOk 8 ⟨11771, 12027, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_161 :
    ltS55_boxOk 8 ⟨12027, 12539, 512, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_162 :
    ltS55_boxOk 8 ⟨12539, 13051, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_163 :
    ltS55_boxOk 8 ⟨13051, 13563, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_164 :
    ltS55_boxOk 8 ⟨13563, 14075, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_165 :
    ltS55_boxOk 8 ⟨14075, 14587, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_166 :
    ltS55_boxOk 8 ⟨14587, 15099, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_167 :
    ltS55_boxOk 8 ⟨15099, 15611, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_168 :
    ltS55_boxOk 8 ⟨15611, 16123, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_169 :
    ltS55_boxOk 8 ⟨16123, 16635, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_170 :
    ltS55_boxOk 8 ⟨16635, 17147, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_171 :
    ltS55_boxOk 8 ⟨17147, 17659, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_172 :
    ltS55_boxOk 8 ⟨17659, 18683, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_173 :
    ltS55_boxOk 8 ⟨18683, 19707, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_174 :
    ltS55_boxOk 8 ⟨19707, 20731, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_175 :
    ltS55_boxOk 8 ⟨20731, 21755, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_176 :
    ltS55_boxOk 8 ⟨21755, 22779, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_177 :
    ltS55_boxOk 8 ⟨22779, 23803, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_178 :
    ltS55_boxOk 8 ⟨23803, 24827, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_179 :
    ltS55_boxOk 8 ⟨24827, 25851, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_180 :
    ltS55_boxOk 8 ⟨25851, 26875, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_181 :
    ltS55_boxOk 8 ⟨26875, 27899, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_182 :
    ltS55_boxOk 8 ⟨27899, 28923, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_183 :
    ltS55_boxOk 8 ⟨28923, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp8_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      8 60 1
      5403 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      8 60 1
      9 1 (ltS55_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_59 <|
  hr
private theorem ltS55_sp8_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      8 60 1
      6363 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      8 60 1
      5403 512 (ltS55_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_119 <|
  hr
private theorem ltS55_sp8_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      8 60 1
      25851 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      8 60 1
      6363 512 (ltS55_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_179 <|
  hr
private theorem ltS55_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      8 60 1
      25851 512 ltS55_sp8_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp8_183 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS55_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      8 60 1
      9 1 ltS55_sp8_boxes = true :=
  ltS55_sp8_ok_s0 <|
  ltS55_sp8_ok_s1 <|
  ltS55_sp8_ok_s2 <|
  ltS55_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
