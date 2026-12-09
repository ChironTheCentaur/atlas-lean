/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 1 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp4_0 :
    ltS20_boxOk 4 ⟨2560, 2561, 512, 26, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_1 :
    ltS20_boxOk 4 ⟨5122, 5123, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_2 :
    ltS20_boxOk 4 ⟨5123, 5124, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_3 :
    ltS20_boxOk 4 ⟨5124, 5125, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_4 :
    ltS20_boxOk 4 ⟨5125, 5126, 1024, 26, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_5 :
    ltS20_boxOk 4 ⟨5126, 5127, 1024, 26, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_6 :
    ltS20_boxOk 4 ⟨5127, 5128, 1024, 26, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_7 :
    ltS20_boxOk 4 ⟨5128, 5129, 1024, 26, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_8 :
    ltS20_boxOk 4 ⟨5129, 5130, 1024, 26, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_9 :
    ltS20_boxOk 4 ⟨5130, 5131, 1024, 26, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_10 :
    ltS20_boxOk 4 ⟨5131, 5132, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_11 :
    ltS20_boxOk 4 ⟨5132, 5133, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_12 :
    ltS20_boxOk 4 ⟨5133, 5135, 1024, 26, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_13 :
    ltS20_boxOk 4 ⟨5135, 5137, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_14 :
    ltS20_boxOk 4 ⟨5137, 5139, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_15 :
    ltS20_boxOk 4 ⟨5139, 5141, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_16 :
    ltS20_boxOk 4 ⟨5141, 5143, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_17 :
    ltS20_boxOk 4 ⟨5143, 5145, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_18 :
    ltS20_boxOk 4 ⟨5145, 5149, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_19 :
    ltS20_boxOk 4 ⟨5149, 5153, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_20 :
    ltS20_boxOk 4 ⟨5153, 5157, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_21 :
    ltS20_boxOk 4 ⟨5157, 5161, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_22 :
    ltS20_boxOk 4 ⟨5161, 5165, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_23 :
    ltS20_boxOk 4 ⟨5165, 5169, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_24 :
    ltS20_boxOk 4 ⟨5169, 5173, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_25 :
    ltS20_boxOk 4 ⟨5173, 5177, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_26 :
    ltS20_boxOk 4 ⟨5177, 5185, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_27 :
    ltS20_boxOk 4 ⟨5185, 5193, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_28 :
    ltS20_boxOk 4 ⟨5193, 5201, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_29 :
    ltS20_boxOk 4 ⟨5201, 5209, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_30 :
    ltS20_boxOk 4 ⟨5209, 5217, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_31 :
    ltS20_boxOk 4 ⟨5217, 5225, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_32 :
    ltS20_boxOk 4 ⟨5225, 5233, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_33 :
    ltS20_boxOk 4 ⟨5233, 5241, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_34 :
    ltS20_boxOk 4 ⟨5241, 5249, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_35 :
    ltS20_boxOk 4 ⟨5249, 5257, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_36 :
    ltS20_boxOk 4 ⟨5257, 5265, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_37 :
    ltS20_boxOk 4 ⟨5265, 5273, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_38 :
    ltS20_boxOk 4 ⟨5273, 5289, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_39 :
    ltS20_boxOk 4 ⟨5289, 5305, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_40 :
    ltS20_boxOk 4 ⟨5305, 5321, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_41 :
    ltS20_boxOk 4 ⟨5321, 5337, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_42 :
    ltS20_boxOk 4 ⟨5337, 5353, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_43 :
    ltS20_boxOk 4 ⟨5353, 5369, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_44 :
    ltS20_boxOk 4 ⟨5369, 5385, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_45 :
    ltS20_boxOk 4 ⟨5385, 5401, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_46 :
    ltS20_boxOk 4 ⟨5401, 5417, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_47 :
    ltS20_boxOk 4 ⟨5417, 5433, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_48 :
    ltS20_boxOk 4 ⟨5433, 5449, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_49 :
    ltS20_boxOk 4 ⟨5449, 5465, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_50 :
    ltS20_boxOk 4 ⟨5465, 5481, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_51 :
    ltS20_boxOk 4 ⟨5481, 5497, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_52 :
    ltS20_boxOk 4 ⟨5497, 5513, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_53 :
    ltS20_boxOk 4 ⟨5513, 5529, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_54 :
    ltS20_boxOk 4 ⟨5529, 5545, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_55 :
    ltS20_boxOk 4 ⟨5545, 5561, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_56 :
    ltS20_boxOk 4 ⟨5561, 5577, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_57 :
    ltS20_boxOk 4 ⟨5577, 5593, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_58 :
    ltS20_boxOk 4 ⟨5593, 5609, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_59 :
    ltS20_boxOk 4 ⟨5609, 5625, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_60 :
    ltS20_boxOk 4 ⟨5625, 5641, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_61 :
    ltS20_boxOk 4 ⟨5641, 5657, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_62 :
    ltS20_boxOk 4 ⟨5657, 5673, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_63 :
    ltS20_boxOk 4 ⟨5673, 5705, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_64 :
    ltS20_boxOk 4 ⟨5705, 5737, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_65 :
    ltS20_boxOk 4 ⟨5737, 5769, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_66 :
    ltS20_boxOk 4 ⟨5769, 5801, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_67 :
    ltS20_boxOk 4 ⟨5801, 5833, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_68 :
    ltS20_boxOk 4 ⟨5833, 5865, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_69 :
    ltS20_boxOk 4 ⟨5865, 5897, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_70 :
    ltS20_boxOk 4 ⟨5897, 5929, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_71 :
    ltS20_boxOk 4 ⟨5929, 5961, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_72 :
    ltS20_boxOk 4 ⟨5961, 5993, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_73 :
    ltS20_boxOk 4 ⟨5993, 6025, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_74 :
    ltS20_boxOk 4 ⟨6025, 6057, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_75 :
    ltS20_boxOk 4 ⟨6057, 6089, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_76 :
    ltS20_boxOk 4 ⟨6089, 6121, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_77 :
    ltS20_boxOk 4 ⟨6121, 6153, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_78 :
    ltS20_boxOk 4 ⟨6153, 6185, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_79 :
    ltS20_boxOk 4 ⟨6185, 6217, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_80 :
    ltS20_boxOk 4 ⟨6217, 6249, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_81 :
    ltS20_boxOk 4 ⟨6249, 6281, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_82 :
    ltS20_boxOk 4 ⟨6281, 6313, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_83 :
    ltS20_boxOk 4 ⟨6313, 6345, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_84 :
    ltS20_boxOk 4 ⟨6345, 6377, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_85 :
    ltS20_boxOk 4 ⟨6377, 6409, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_86 :
    ltS20_boxOk 4 ⟨6409, 6441, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_87 :
    ltS20_boxOk 4 ⟨6441, 6473, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_88 :
    ltS20_boxOk 4 ⟨6473, 6505, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_89 :
    ltS20_boxOk 4 ⟨6505, 6537, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_90 :
    ltS20_boxOk 4 ⟨6537, 6569, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_91 :
    ltS20_boxOk 4 ⟨6569, 6601, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_92 :
    ltS20_boxOk 4 ⟨6601, 6633, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_93 :
    ltS20_boxOk 4 ⟨6633, 6649, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_94 :
    ltS20_boxOk 4 ⟨6649, 6665, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_95 :
    ltS20_boxOk 4 ⟨6665, 6681, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_96 :
    ltS20_boxOk 4 ⟨6681, 6697, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_97 :
    ltS20_boxOk 4 ⟨6697, 6713, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_98 :
    ltS20_boxOk 4 ⟨6713, 6729, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_99 :
    ltS20_boxOk 4 ⟨6729, 6745, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_100 :
    ltS20_boxOk 4 ⟨6745, 6761, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_101 :
    ltS20_boxOk 4 ⟨6761, 6777, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_102 :
    ltS20_boxOk 4 ⟨6777, 6793, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_103 :
    ltS20_boxOk 4 ⟨6793, 6809, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_104 :
    ltS20_boxOk 4 ⟨6809, 6825, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_105 :
    ltS20_boxOk 4 ⟨6825, 6841, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_106 :
    ltS20_boxOk 4 ⟨6841, 6857, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_107 :
    ltS20_boxOk 4 ⟨6857, 6873, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_108 :
    ltS20_boxOk 4 ⟨6873, 6889, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_109 :
    ltS20_boxOk 4 ⟨6889, 6905, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_110 :
    ltS20_boxOk 4 ⟨6905, 6921, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_111 :
    ltS20_boxOk 4 ⟨6921, 6937, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_112 :
    ltS20_boxOk 4 ⟨6937, 6953, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_113 :
    ltS20_boxOk 4 ⟨6953, 6969, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_114 :
    ltS20_boxOk 4 ⟨6969, 6985, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_115 :
    ltS20_boxOk 4 ⟨6985, 7001, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_116 :
    ltS20_boxOk 4 ⟨7001, 7017, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_117 :
    ltS20_boxOk 4 ⟨7017, 7033, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_118 :
    ltS20_boxOk 4 ⟨7033, 7049, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_119 :
    ltS20_boxOk 4 ⟨7049, 7065, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_120 :
    ltS20_boxOk 4 ⟨7065, 7081, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_121 :
    ltS20_boxOk 4 ⟨7081, 7097, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_122 :
    ltS20_boxOk 4 ⟨7097, 7113, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_123 :
    ltS20_boxOk 4 ⟨7113, 7129, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_124 :
    ltS20_boxOk 4 ⟨7129, 7145, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_125 :
    ltS20_boxOk 4 ⟨7145, 7161, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_126 :
    ltS20_boxOk 4 ⟨7161, 7177, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_127 :
    ltS20_boxOk 4 ⟨7177, 7193, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_128 :
    ltS20_boxOk 4 ⟨7193, 7209, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_129 :
    ltS20_boxOk 4 ⟨7209, 7225, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_130 :
    ltS20_boxOk 4 ⟨7225, 7241, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_131 :
    ltS20_boxOk 4 ⟨7241, 7257, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_132 :
    ltS20_boxOk 4 ⟨7257, 7273, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_133 :
    ltS20_boxOk 4 ⟨7273, 7289, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_134 :
    ltS20_boxOk 4 ⟨7289, 7305, 1024, 25, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_135 :
    ltS20_boxOk 4 ⟨7305, 7313, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_136 :
    ltS20_boxOk 4 ⟨7313, 7321, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_137 :
    ltS20_boxOk 4 ⟨7321, 7329, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_138 :
    ltS20_boxOk 4 ⟨7329, 7337, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_139 :
    ltS20_boxOk 4 ⟨7337, 7345, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_140 :
    ltS20_boxOk 4 ⟨7345, 7353, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_141 :
    ltS20_boxOk 4 ⟨7353, 7361, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_142 :
    ltS20_boxOk 4 ⟨7361, 7369, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_143 :
    ltS20_boxOk 4 ⟨7369, 7377, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_144 :
    ltS20_boxOk 4 ⟨7377, 7385, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_145 :
    ltS20_boxOk 4 ⟨7385, 7393, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_146 :
    ltS20_boxOk 4 ⟨7393, 7401, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_147 :
    ltS20_boxOk 4 ⟨7401, 7409, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_148 :
    ltS20_boxOk 4 ⟨7409, 7417, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_149 :
    ltS20_boxOk 4 ⟨7417, 7425, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_150 :
    ltS20_boxOk 4 ⟨7425, 7433, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_151 :
    ltS20_boxOk 4 ⟨7433, 7441, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_152 :
    ltS20_boxOk 4 ⟨7441, 7449, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_153 :
    ltS20_boxOk 4 ⟨7449, 7457, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_154 :
    ltS20_boxOk 4 ⟨7457, 7465, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_155 :
    ltS20_boxOk 4 ⟨7465, 7473, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_156 :
    ltS20_boxOk 4 ⟨7473, 7481, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_157 :
    ltS20_boxOk 4 ⟨7481, 7489, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_158 :
    ltS20_boxOk 4 ⟨7489, 7497, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_159 :
    ltS20_boxOk 4 ⟨7497, 7505, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_160 :
    ltS20_boxOk 4 ⟨7505, 7513, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_161 :
    ltS20_boxOk 4 ⟨7513, 7521, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_162 :
    ltS20_boxOk 4 ⟨7521, 7529, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_163 :
    ltS20_boxOk 4 ⟨7529, 7537, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_164 :
    ltS20_boxOk 4 ⟨7537, 7545, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_165 :
    ltS20_boxOk 4 ⟨7545, 7553, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_166 :
    ltS20_boxOk 4 ⟨7553, 7561, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_167 :
    ltS20_boxOk 4 ⟨7561, 7569, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_168 :
    ltS20_boxOk 4 ⟨7569, 7577, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_169 :
    ltS20_boxOk 4 ⟨7577, 7585, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_170 :
    ltS20_boxOk 4 ⟨7585, 7593, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_171 :
    ltS20_boxOk 4 ⟨7593, 7601, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_172 :
    ltS20_boxOk 4 ⟨7601, 7609, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_173 :
    ltS20_boxOk 4 ⟨7609, 7617, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_174 :
    ltS20_boxOk 4 ⟨7617, 7625, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_175 :
    ltS20_boxOk 4 ⟨7625, 7633, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_176 :
    ltS20_boxOk 4 ⟨7633, 7641, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_177 :
    ltS20_boxOk 4 ⟨7641, 7649, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_178 :
    ltS20_boxOk 4 ⟨7649, 7657, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_179 :
    ltS20_boxOk 4 ⟨7657, 7665, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_180 :
    ltS20_boxOk 4 ⟨7665, 7673, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_181 :
    ltS20_boxOk 4 ⟨7673, 7681, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_182 :
    ltS20_boxOk 4 ⟨7681, 7689, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_183 :
    ltS20_boxOk 4 ⟨7689, 7697, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_184 :
    ltS20_boxOk 4 ⟨7697, 7705, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_185 :
    ltS20_boxOk 4 ⟨7705, 7713, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_186 :
    ltS20_boxOk 4 ⟨7713, 7721, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_187 :
    ltS20_boxOk 4 ⟨7721, 7729, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_188 :
    ltS20_boxOk 4 ⟨7729, 7737, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_189 :
    ltS20_boxOk 4 ⟨7737, 7745, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_190 :
    ltS20_boxOk 4 ⟨7745, 7753, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_191 :
    ltS20_boxOk 4 ⟨7753, 7761, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_192 :
    ltS20_boxOk 4 ⟨7761, 7769, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_193 :
    ltS20_boxOk 4 ⟨7769, 7777, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_194 :
    ltS20_boxOk 4 ⟨7777, 7785, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_195 :
    ltS20_boxOk 4 ⟨7785, 7793, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_196 :
    ltS20_boxOk 4 ⟨7793, 7801, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_197 :
    ltS20_boxOk 4 ⟨7801, 7809, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_198 :
    ltS20_boxOk 4 ⟨7809, 7817, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_199 :
    ltS20_boxOk 4 ⟨7817, 7825, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_200 :
    ltS20_boxOk 4 ⟨7825, 7833, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_201 :
    ltS20_boxOk 4 ⟨7833, 7841, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_202 :
    ltS20_boxOk 4 ⟨7841, 7849, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_203 :
    ltS20_boxOk 4 ⟨7849, 7857, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_204 :
    ltS20_boxOk 4 ⟨7857, 7865, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_205 :
    ltS20_boxOk 4 ⟨7865, 7873, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_206 :
    ltS20_boxOk 4 ⟨7873, 7889, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_207 :
    ltS20_boxOk 4 ⟨7889, 7905, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_208 :
    ltS20_boxOk 4 ⟨7905, 7921, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_209 :
    ltS20_boxOk 4 ⟨7921, 7937, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_210 :
    ltS20_boxOk 4 ⟨7937, 7953, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_211 :
    ltS20_boxOk 4 ⟨7953, 7969, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_212 :
    ltS20_boxOk 4 ⟨7969, 7985, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_213 :
    ltS20_boxOk 4 ⟨7985, 8001, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_214 :
    ltS20_boxOk 4 ⟨8001, 8017, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_215 :
    ltS20_boxOk 4 ⟨8017, 8033, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_216 :
    ltS20_boxOk 4 ⟨8033, 8049, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_217 :
    ltS20_boxOk 4 ⟨8049, 8065, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_218 :
    ltS20_boxOk 4 ⟨8065, 8081, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_219 :
    ltS20_boxOk 4 ⟨8081, 8097, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_220 :
    ltS20_boxOk 4 ⟨8097, 8113, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_221 :
    ltS20_boxOk 4 ⟨8113, 8129, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_222 :
    ltS20_boxOk 4 ⟨8129, 8145, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_223 :
    ltS20_boxOk 4 ⟨8145, 8161, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_224 :
    ltS20_boxOk 4 ⟨8161, 8177, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_225 :
    ltS20_boxOk 4 ⟨8177, 8193, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_226 :
    ltS20_boxOk 4 ⟨8193, 8209, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_227 :
    ltS20_boxOk 4 ⟨8209, 8225, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_228 :
    ltS20_boxOk 4 ⟨8225, 8241, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_229 :
    ltS20_boxOk 4 ⟨8241, 8257, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_230 :
    ltS20_boxOk 4 ⟨8257, 8273, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_231 :
    ltS20_boxOk 4 ⟨8273, 8289, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_232 :
    ltS20_boxOk 4 ⟨8289, 8305, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_233 :
    ltS20_boxOk 4 ⟨8305, 8321, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_234 :
    ltS20_boxOk 4 ⟨8321, 8337, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_235 :
    ltS20_boxOk 4 ⟨8337, 8353, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_236 :
    ltS20_boxOk 4 ⟨8353, 8369, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_237 :
    ltS20_boxOk 4 ⟨8369, 8385, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_238 :
    ltS20_boxOk 4 ⟨8385, 8401, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_239 :
    ltS20_boxOk 4 ⟨8401, 8417, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_240 :
    ltS20_boxOk 4 ⟨8417, 8433, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_241 :
    ltS20_boxOk 4 ⟨8433, 8449, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_242 :
    ltS20_boxOk 4 ⟨8449, 8465, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_243 :
    ltS20_boxOk 4 ⟨8465, 8481, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_244 :
    ltS20_boxOk 4 ⟨8481, 8497, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_245 :
    ltS20_boxOk 4 ⟨8497, 8513, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_246 :
    ltS20_boxOk 4 ⟨8513, 8529, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_247 :
    ltS20_boxOk 4 ⟨8529, 8545, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_248 :
    ltS20_boxOk 4 ⟨8545, 8561, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_249 :
    ltS20_boxOk 4 ⟨8561, 8577, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_250 :
    ltS20_boxOk 4 ⟨8577, 8593, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_251 :
    ltS20_boxOk 4 ⟨8593, 8609, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_252 :
    ltS20_boxOk 4 ⟨8609, 8641, 1024, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_253 :
    ltS20_boxOk 4 ⟨8641, 8673, 1024, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_254 :
    ltS20_boxOk 4 ⟨8673, 8705, 1024, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_255 :
    ltS20_boxOk 4 ⟨8705, 8737, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_256 :
    ltS20_boxOk 4 ⟨8737, 8769, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_257 :
    ltS20_boxOk 4 ⟨8769, 8801, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_258 :
    ltS20_boxOk 4 ⟨8801, 8833, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_259 :
    ltS20_boxOk 4 ⟨8833, 8865, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_260 :
    ltS20_boxOk 4 ⟨8865, 8897, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_261 :
    ltS20_boxOk 4 ⟨8897, 8929, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_262 :
    ltS20_boxOk 4 ⟨8929, 8961, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_263 :
    ltS20_boxOk 4 ⟨8961, 8993, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_264 :
    ltS20_boxOk 4 ⟨8993, 9025, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_265 :
    ltS20_boxOk 4 ⟨9025, 9057, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_266 :
    ltS20_boxOk 4 ⟨9057, 9089, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_267 :
    ltS20_boxOk 4 ⟨9089, 9121, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_268 :
    ltS20_boxOk 4 ⟨9121, 9153, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_269 :
    ltS20_boxOk 4 ⟨9153, 9185, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_270 :
    ltS20_boxOk 4 ⟨9185, 9217, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_271 :
    ltS20_boxOk 4 ⟨9217, 9249, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_272 :
    ltS20_boxOk 4 ⟨9249, 9281, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_273 :
    ltS20_boxOk 4 ⟨9281, 9313, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_274 :
    ltS20_boxOk 4 ⟨9313, 9345, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_275 :
    ltS20_boxOk 4 ⟨9345, 9377, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_276 :
    ltS20_boxOk 4 ⟨9377, 9409, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_277 :
    ltS20_boxOk 4 ⟨9409, 9441, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_278 :
    ltS20_boxOk 4 ⟨9441, 9473, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_279 :
    ltS20_boxOk 4 ⟨9473, 9505, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_280 :
    ltS20_boxOk 4 ⟨9505, 9537, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_281 :
    ltS20_boxOk 4 ⟨9537, 9569, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_282 :
    ltS20_boxOk 4 ⟨9569, 9601, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_283 :
    ltS20_boxOk 4 ⟨9601, 9633, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_284 :
    ltS20_boxOk 4 ⟨9633, 9665, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_285 :
    ltS20_boxOk 4 ⟨9665, 9697, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_286 :
    ltS20_boxOk 4 ⟨9697, 9729, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_287 :
    ltS20_boxOk 4 ⟨9729, 9761, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_288 :
    ltS20_boxOk 4 ⟨9761, 9793, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_289 :
    ltS20_boxOk 4 ⟨9793, 9825, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_290 :
    ltS20_boxOk 4 ⟨9825, 9857, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_291 :
    ltS20_boxOk 4 ⟨9857, 9889, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_292 :
    ltS20_boxOk 4 ⟨9889, 9921, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_293 :
    ltS20_boxOk 4 ⟨9921, 9953, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_294 :
    ltS20_boxOk 4 ⟨9953, 9985, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_295 :
    ltS20_boxOk 4 ⟨9985, 10017, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_296 :
    ltS20_boxOk 4 ⟨10017, 10049, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_297 :
    ltS20_boxOk 4 ⟨10049, 10081, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_298 :
    ltS20_boxOk 4 ⟨10081, 10113, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_299 :
    ltS20_boxOk 4 ⟨10113, 10145, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_300 :
    ltS20_boxOk 4 ⟨10145, 10177, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_301 :
    ltS20_boxOk 4 ⟨10177, 10209, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_302 :
    ltS20_boxOk 4 ⟨10209, 10241, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_303 :
    ltS20_boxOk 4 ⟨10241, 10273, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_304 :
    ltS20_boxOk 4 ⟨10273, 10305, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_305 :
    ltS20_boxOk 4 ⟨10305, 10337, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_306 :
    ltS20_boxOk 4 ⟨10337, 10369, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_307 :
    ltS20_boxOk 4 ⟨10369, 10401, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_308 :
    ltS20_boxOk 4 ⟨10401, 10433, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_309 :
    ltS20_boxOk 4 ⟨10433, 10465, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_310 :
    ltS20_boxOk 4 ⟨10465, 10497, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_311 :
    ltS20_boxOk 4 ⟨10497, 10529, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_312 :
    ltS20_boxOk 4 ⟨10529, 10561, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_313 :
    ltS20_boxOk 4 ⟨10561, 10593, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_314 :
    ltS20_boxOk 4 ⟨10593, 10625, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_315 :
    ltS20_boxOk 4 ⟨10625, 10657, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_316 :
    ltS20_boxOk 4 ⟨10657, 10689, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_317 :
    ltS20_boxOk 4 ⟨10689, 10721, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_318 :
    ltS20_boxOk 4 ⟨10721, 10753, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_319 :
    ltS20_boxOk 4 ⟨10753, 10785, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_320 :
    ltS20_boxOk 4 ⟨10785, 10817, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_321 :
    ltS20_boxOk 4 ⟨10817, 10849, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_322 :
    ltS20_boxOk 4 ⟨10849, 10881, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_323 :
    ltS20_boxOk 4 ⟨10881, 10913, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_324 :
    ltS20_boxOk 4 ⟨10913, 10945, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_325 :
    ltS20_boxOk 4 ⟨10945, 10977, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_326 :
    ltS20_boxOk 4 ⟨10977, 11009, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_327 :
    ltS20_boxOk 4 ⟨11009, 11041, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_328 :
    ltS20_boxOk 4 ⟨11041, 11073, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_329 :
    ltS20_boxOk 4 ⟨11073, 11105, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_330 :
    ltS20_boxOk 4 ⟨11105, 11137, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_331 :
    ltS20_boxOk 4 ⟨11137, 11169, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_332 :
    ltS20_boxOk 4 ⟨11169, 11201, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_333 :
    ltS20_boxOk 4 ⟨11201, 11233, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_334 :
    ltS20_boxOk 4 ⟨11233, 11265, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_335 :
    ltS20_boxOk 4 ⟨11265, 11297, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_336 :
    ltS20_boxOk 4 ⟨11297, 11329, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_337 :
    ltS20_boxOk 4 ⟨11329, 11361, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_338 :
    ltS20_boxOk 4 ⟨11361, 11393, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_339 :
    ltS20_boxOk 4 ⟨11393, 11425, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_340 :
    ltS20_boxOk 4 ⟨11425, 11457, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_341 :
    ltS20_boxOk 4 ⟨11457, 11489, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_342 :
    ltS20_boxOk 4 ⟨11489, 11521, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_343 :
    ltS20_boxOk 4 ⟨11521, 11553, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_344 :
    ltS20_boxOk 4 ⟨11553, 11585, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_345 :
    ltS20_boxOk 4 ⟨11585, 11617, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_346 :
    ltS20_boxOk 4 ⟨11617, 11649, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_347 :
    ltS20_boxOk 4 ⟨11649, 11681, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_348 :
    ltS20_boxOk 4 ⟨11681, 11713, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_349 :
    ltS20_boxOk 4 ⟨11713, 11745, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_350 :
    ltS20_boxOk 4 ⟨11745, 11777, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_351 :
    ltS20_boxOk 4 ⟨11777, 11809, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_352 :
    ltS20_boxOk 4 ⟨11809, 11873, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_353 :
    ltS20_boxOk 4 ⟨11873, 11937, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_354 :
    ltS20_boxOk 4 ⟨11937, 12001, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_355 :
    ltS20_boxOk 4 ⟨12001, 12065, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_356 :
    ltS20_boxOk 4 ⟨12065, 12129, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_357 :
    ltS20_boxOk 4 ⟨12129, 12193, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_358 :
    ltS20_boxOk 4 ⟨12193, 12257, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_359 :
    ltS20_boxOk 4 ⟨12257, 12321, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_360 :
    ltS20_boxOk 4 ⟨12321, 12385, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_361 :
    ltS20_boxOk 4 ⟨12385, 12449, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_362 :
    ltS20_boxOk 4 ⟨12449, 12513, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_363 :
    ltS20_boxOk 4 ⟨12513, 12577, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_364 :
    ltS20_boxOk 4 ⟨12577, 12641, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_365 :
    ltS20_boxOk 4 ⟨12641, 12705, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_366 :
    ltS20_boxOk 4 ⟨12705, 12769, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_367 :
    ltS20_boxOk 4 ⟨12769, 12833, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_368 :
    ltS20_boxOk 4 ⟨12833, 12897, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_369 :
    ltS20_boxOk 4 ⟨12897, 12961, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_370 :
    ltS20_boxOk 4 ⟨12961, 13025, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_371 :
    ltS20_boxOk 4 ⟨13025, 13089, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_372 :
    ltS20_boxOk 4 ⟨13089, 13153, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_373 :
    ltS20_boxOk 4 ⟨13153, 13217, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_374 :
    ltS20_boxOk 4 ⟨13217, 13281, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_375 :
    ltS20_boxOk 4 ⟨13281, 13345, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_376 :
    ltS20_boxOk 4 ⟨13345, 13409, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_377 :
    ltS20_boxOk 4 ⟨13409, 13473, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_378 :
    ltS20_boxOk 4 ⟨13473, 13537, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_379 :
    ltS20_boxOk 4 ⟨13537, 13601, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_380 :
    ltS20_boxOk 4 ⟨13601, 13665, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_381 :
    ltS20_boxOk 4 ⟨13665, 13729, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_382 :
    ltS20_boxOk 4 ⟨13729, 13857, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_383 :
    ltS20_boxOk 4 ⟨13857, 13985, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_384 :
    ltS20_boxOk 4 ⟨13985, 14113, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_385 :
    ltS20_boxOk 4 ⟨14113, 14241, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_386 :
    ltS20_boxOk 4 ⟨14241, 14369, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_387 :
    ltS20_boxOk 4 ⟨14369, 14497, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_388 :
    ltS20_boxOk 4 ⟨14497, 14625, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_389 :
    ltS20_boxOk 4 ⟨14625, 14753, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_390 :
    ltS20_boxOk 4 ⟨14753, 14881, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_391 :
    ltS20_boxOk 4 ⟨14881, 15009, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_392 :
    ltS20_boxOk 4 ⟨15009, 15137, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_393 :
    ltS20_boxOk 4 ⟨15137, 15265, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_394 :
    ltS20_boxOk 4 ⟨15265, 15393, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_395 :
    ltS20_boxOk 4 ⟨15393, 15521, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_396 :
    ltS20_boxOk 4 ⟨15521, 15649, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_397 :
    ltS20_boxOk 4 ⟨15649, 15777, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_398 :
    ltS20_boxOk 4 ⟨15777, 15905, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_399 :
    ltS20_boxOk 4 ⟨15905, 16033, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_400 :
    ltS20_boxOk 4 ⟨16033, 16161, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_401 :
    ltS20_boxOk 4 ⟨16161, 16289, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_402 :
    ltS20_boxOk 4 ⟨16289, 16417, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_403 :
    ltS20_boxOk 4 ⟨16417, 16545, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_404 :
    ltS20_boxOk 4 ⟨16545, 16673, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_405 :
    ltS20_boxOk 4 ⟨16673, 16801, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_406 :
    ltS20_boxOk 4 ⟨16801, 16929, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_407 :
    ltS20_boxOk 4 ⟨16929, 17185, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_408 :
    ltS20_boxOk 4 ⟨17185, 17441, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_409 :
    ltS20_boxOk 4 ⟨17441, 17697, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_410 :
    ltS20_boxOk 4 ⟨17697, 17953, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_411 :
    ltS20_boxOk 4 ⟨17953, 18209, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_412 :
    ltS20_boxOk 4 ⟨18209, 18465, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_413 :
    ltS20_boxOk 4 ⟨18465, 18721, 1024, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_414 :
    ltS20_boxOk 4 ⟨18721, 18977, 1024, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_415 :
    ltS20_boxOk 4 ⟨18977, 19233, 1024, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_416 :
    ltS20_boxOk 4 ⟨19233, 19489, 1024, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_417 :
    ltS20_boxOk 4 ⟨19489, 19745, 1024, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_418 :
    ltS20_boxOk 4 ⟨19745, 20001, 1024, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_419 :
    ltS20_boxOk 4 ⟨20001, 20257, 1024, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_420 :
    ltS20_boxOk 4 ⟨20257, 20513, 1024, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_421 :
    ltS20_boxOk 4 ⟨20513, 20769, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_422 :
    ltS20_boxOk 4 ⟨20769, 21025, 1024, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_423 :
    ltS20_boxOk 4 ⟨21025, 21281, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_424 :
    ltS20_boxOk 4 ⟨21281, 21537, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_425 :
    ltS20_boxOk 4 ⟨21537, 21793, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_426 :
    ltS20_boxOk 4 ⟨21793, 22049, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_427 :
    ltS20_boxOk 4 ⟨22049, 22305, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_428 :
    ltS20_boxOk 4 ⟨22305, 22561, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_429 :
    ltS20_boxOk 4 ⟨22561, 23073, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_430 :
    ltS20_boxOk 4 ⟨23073, 23585, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_431 :
    ltS20_boxOk 4 ⟨23585, 24097, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_432 :
    ltS20_boxOk 4 ⟨24097, 24609, 1024, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_433 :
    ltS20_boxOk 4 ⟨24609, 25121, 1024, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_434 :
    ltS20_boxOk 4 ⟨25121, 25633, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_435 :
    ltS20_boxOk 4 ⟨25633, 26145, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_436 :
    ltS20_boxOk 4 ⟨26145, 26657, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_437 :
    ltS20_boxOk 4 ⟨26657, 27169, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_438 :
    ltS20_boxOk 4 ⟨27169, 27681, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_439 :
    ltS20_boxOk 4 ⟨27681, 28193, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_440 :
    ltS20_boxOk 4 ⟨28193, 28705, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_441 :
    ltS20_boxOk 4 ⟨28705, 29217, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_442 :
    ltS20_boxOk 4 ⟨29217, 29729, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_443 :
    ltS20_boxOk 4 ⟨29729, 30241, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_444 :
    ltS20_boxOk 4 ⟨30241, 30753, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_445 :
    ltS20_boxOk 4 ⟨30753, 31265, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_446 :
    ltS20_boxOk 4 ⟨31265, 31777, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_447 :
    ltS20_boxOk 4 ⟨31777, 32289, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_448 :
    ltS20_boxOk 4 ⟨32289, 32801, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_449 :
    ltS20_boxOk 4 ⟨32801, 33313, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_450 :
    ltS20_boxOk 4 ⟨33313, 33825, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_451 :
    ltS20_boxOk 4 ⟨33825, 34849, 1024, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_452 :
    ltS20_boxOk 4 ⟨34849, 35873, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_453 :
    ltS20_boxOk 4 ⟨35873, 36897, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_454 :
    ltS20_boxOk 4 ⟨36897, 37921, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_455 :
    ltS20_boxOk 4 ⟨37921, 38945, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_456 :
    ltS20_boxOk 4 ⟨38945, 39969, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_457 :
    ltS20_boxOk 4 ⟨39969, 40993, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_458 :
    ltS20_boxOk 4 ⟨40993, 42017, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_459 :
    ltS20_boxOk 4 ⟨42017, 43041, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_460 :
    ltS20_boxOk 4 ⟨43041, 44065, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_461 :
    ltS20_boxOk 4 ⟨44065, 45089, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_462 :
    ltS20_boxOk 4 ⟨45089, 46113, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_463 :
    ltS20_boxOk 4 ⟨46113, 47137, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_464 :
    ltS20_boxOk 4 ⟨47137, 48161, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_465 :
    ltS20_boxOk 4 ⟨48161, 49185, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_466 :
    ltS20_boxOk 4 ⟨49185, 50209, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_467 :
    ltS20_boxOk 4 ⟨50209, 51233, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_468 :
    ltS20_boxOk 4 ⟨51233, 52257, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_469 :
    ltS20_boxOk 4 ⟨52257, 53281, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_470 :
    ltS20_boxOk 4 ⟨53281, 54305, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_471 :
    ltS20_boxOk 4 ⟨54305, 55329, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_472 :
    ltS20_boxOk 4 ⟨55329, 57344, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      5625 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      5 1 (ltS20_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_59 <|
  hr
private theorem ltS20_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      7065 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      5625 1024 (ltS20_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_119 <|
  hr
private theorem ltS20_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      7665 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      7065 1024 (ltS20_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_179 <|
  hr
private theorem ltS20_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      8417 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      7665 1024 (ltS20_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_239 <|
  hr
private theorem ltS20_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      10145 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      8417 1024 (ltS20_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_299 <|
  hr
private theorem ltS20_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      12321 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      10145 1024 (ltS20_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_359 <|
  hr
private theorem ltS20_sp4_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      20257 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      12321 1024 (ltS20_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_419 <|
  hr
private theorem ltS20_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      20257 1024 ltS20_sp4_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp4_472 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      4 56 1
      5 1 ltS20_sp4_boxes = true :=
  ltS20_sp4_ok_s0 <|
  ltS20_sp4_ok_s1 <|
  ltS20_sp4_ok_s2 <|
  ltS20_sp4_ok_s3 <|
  ltS20_sp4_ok_s4 <|
  ltS20_sp4_ok_s5 <|
  ltS20_sp4_ok_s6 <|
  ltS20_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
