/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Core

/-!
# Single Spin Chunk 1 for `[0.5120, 0.5125] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS50` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS50_sp4_0 :
    ltS50_boxOk 4 ⟨5120, 5121, 1024, 28, 12, 2⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_1 :
    ltS50_boxOk 4 ⟨5121, 5122, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_2 :
    ltS50_boxOk 4 ⟨5122, 5123, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_3 :
    ltS50_boxOk 4 ⟨5123, 5125, 1024, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_4 :
    ltS50_boxOk 4 ⟨5125, 5127, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_5 :
    ltS50_boxOk 4 ⟨5127, 5129, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_6 :
    ltS50_boxOk 4 ⟨5129, 5131, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_7 :
    ltS50_boxOk 4 ⟨5131, 5133, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_8 :
    ltS50_boxOk 4 ⟨5133, 5135, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_9 :
    ltS50_boxOk 4 ⟨5135, 5137, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_10 :
    ltS50_boxOk 4 ⟨5137, 5139, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_11 :
    ltS50_boxOk 4 ⟨5139, 5141, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_12 :
    ltS50_boxOk 4 ⟨5141, 5143, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_13 :
    ltS50_boxOk 4 ⟨5143, 5145, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_14 :
    ltS50_boxOk 4 ⟨5145, 5147, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_15 :
    ltS50_boxOk 4 ⟨5147, 5149, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_16 :
    ltS50_boxOk 4 ⟨5149, 5153, 1024, 28, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_17 :
    ltS50_boxOk 4 ⟨5153, 5157, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_18 :
    ltS50_boxOk 4 ⟨5157, 5161, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_19 :
    ltS50_boxOk 4 ⟨5161, 5165, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_20 :
    ltS50_boxOk 4 ⟨5165, 5169, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_21 :
    ltS50_boxOk 4 ⟨5169, 5173, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_22 :
    ltS50_boxOk 4 ⟨5173, 5177, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_23 :
    ltS50_boxOk 4 ⟨5177, 5181, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_24 :
    ltS50_boxOk 4 ⟨5181, 5185, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_25 :
    ltS50_boxOk 4 ⟨5185, 5189, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_26 :
    ltS50_boxOk 4 ⟨5189, 5193, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_27 :
    ltS50_boxOk 4 ⟨5193, 5197, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_28 :
    ltS50_boxOk 4 ⟨5197, 5201, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_29 :
    ltS50_boxOk 4 ⟨5201, 5205, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_30 :
    ltS50_boxOk 4 ⟨5205, 5209, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_31 :
    ltS50_boxOk 4 ⟨5209, 5213, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_32 :
    ltS50_boxOk 4 ⟨5213, 5217, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_33 :
    ltS50_boxOk 4 ⟨5217, 5221, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_34 :
    ltS50_boxOk 4 ⟨5221, 5225, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_35 :
    ltS50_boxOk 4 ⟨5225, 5229, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_36 :
    ltS50_boxOk 4 ⟨5229, 5233, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_37 :
    ltS50_boxOk 4 ⟨5233, 5237, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_38 :
    ltS50_boxOk 4 ⟨5237, 5241, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_39 :
    ltS50_boxOk 4 ⟨5241, 5245, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_40 :
    ltS50_boxOk 4 ⟨5245, 5249, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_41 :
    ltS50_boxOk 4 ⟨5249, 5253, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_42 :
    ltS50_boxOk 4 ⟨5253, 5257, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_43 :
    ltS50_boxOk 4 ⟨5257, 5261, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_44 :
    ltS50_boxOk 4 ⟨5261, 5265, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_45 :
    ltS50_boxOk 4 ⟨5265, 5269, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_46 :
    ltS50_boxOk 4 ⟨5269, 5273, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_47 :
    ltS50_boxOk 4 ⟨5273, 5277, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_48 :
    ltS50_boxOk 4 ⟨5277, 5281, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_49 :
    ltS50_boxOk 4 ⟨5281, 5285, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_50 :
    ltS50_boxOk 4 ⟨5285, 5289, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_51 :
    ltS50_boxOk 4 ⟨5289, 5293, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_52 :
    ltS50_boxOk 4 ⟨5293, 5297, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_53 :
    ltS50_boxOk 4 ⟨5297, 5301, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_54 :
    ltS50_boxOk 4 ⟨5301, 5305, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_55 :
    ltS50_boxOk 4 ⟨5305, 5309, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_56 :
    ltS50_boxOk 4 ⟨5309, 5313, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_57 :
    ltS50_boxOk 4 ⟨5313, 5317, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_58 :
    ltS50_boxOk 4 ⟨5317, 5321, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_59 :
    ltS50_boxOk 4 ⟨5321, 5325, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_60 :
    ltS50_boxOk 4 ⟨5325, 5329, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_61 :
    ltS50_boxOk 4 ⟨5329, 5333, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_62 :
    ltS50_boxOk 4 ⟨5333, 5337, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_63 :
    ltS50_boxOk 4 ⟨5337, 5341, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_64 :
    ltS50_boxOk 4 ⟨5341, 5345, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_65 :
    ltS50_boxOk 4 ⟨5345, 5349, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_66 :
    ltS50_boxOk 4 ⟨5349, 5353, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_67 :
    ltS50_boxOk 4 ⟨5353, 5357, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_68 :
    ltS50_boxOk 4 ⟨5357, 5365, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_69 :
    ltS50_boxOk 4 ⟨5365, 5373, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_70 :
    ltS50_boxOk 4 ⟨5373, 5381, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_71 :
    ltS50_boxOk 4 ⟨5381, 5389, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_72 :
    ltS50_boxOk 4 ⟨5389, 5397, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_73 :
    ltS50_boxOk 4 ⟨5397, 5405, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_74 :
    ltS50_boxOk 4 ⟨5405, 5413, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_75 :
    ltS50_boxOk 4 ⟨5413, 5421, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_76 :
    ltS50_boxOk 4 ⟨5421, 5429, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_77 :
    ltS50_boxOk 4 ⟨5429, 5437, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_78 :
    ltS50_boxOk 4 ⟨5437, 5445, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_79 :
    ltS50_boxOk 4 ⟨5445, 5453, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_80 :
    ltS50_boxOk 4 ⟨5453, 5461, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_81 :
    ltS50_boxOk 4 ⟨5461, 5469, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_82 :
    ltS50_boxOk 4 ⟨5469, 5477, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_83 :
    ltS50_boxOk 4 ⟨5477, 5485, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_84 :
    ltS50_boxOk 4 ⟨5485, 5493, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_85 :
    ltS50_boxOk 4 ⟨5493, 5501, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_86 :
    ltS50_boxOk 4 ⟨5501, 5509, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_87 :
    ltS50_boxOk 4 ⟨5509, 5517, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_88 :
    ltS50_boxOk 4 ⟨5517, 5525, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_89 :
    ltS50_boxOk 4 ⟨5525, 5533, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_90 :
    ltS50_boxOk 4 ⟨5533, 5541, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_91 :
    ltS50_boxOk 4 ⟨5541, 5549, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_92 :
    ltS50_boxOk 4 ⟨5549, 5557, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_93 :
    ltS50_boxOk 4 ⟨5557, 5565, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_94 :
    ltS50_boxOk 4 ⟨5565, 5573, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_95 :
    ltS50_boxOk 4 ⟨5573, 5581, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_96 :
    ltS50_boxOk 4 ⟨5581, 5589, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_97 :
    ltS50_boxOk 4 ⟨5589, 5597, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_98 :
    ltS50_boxOk 4 ⟨5597, 5605, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_99 :
    ltS50_boxOk 4 ⟨5605, 5613, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_100 :
    ltS50_boxOk 4 ⟨5613, 5621, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_101 :
    ltS50_boxOk 4 ⟨5621, 5629, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_102 :
    ltS50_boxOk 4 ⟨5629, 5637, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_103 :
    ltS50_boxOk 4 ⟨5637, 5645, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_104 :
    ltS50_boxOk 4 ⟨5645, 5653, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_105 :
    ltS50_boxOk 4 ⟨5653, 5661, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_106 :
    ltS50_boxOk 4 ⟨5661, 5669, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_107 :
    ltS50_boxOk 4 ⟨5669, 5677, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_108 :
    ltS50_boxOk 4 ⟨5677, 5685, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_109 :
    ltS50_boxOk 4 ⟨5685, 5693, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_110 :
    ltS50_boxOk 4 ⟨5693, 5701, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_111 :
    ltS50_boxOk 4 ⟨5701, 5709, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_112 :
    ltS50_boxOk 4 ⟨5709, 5717, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_113 :
    ltS50_boxOk 4 ⟨5717, 5725, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_114 :
    ltS50_boxOk 4 ⟨5725, 5733, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_115 :
    ltS50_boxOk 4 ⟨5733, 5741, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_116 :
    ltS50_boxOk 4 ⟨5741, 5749, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_117 :
    ltS50_boxOk 4 ⟨5749, 5757, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_118 :
    ltS50_boxOk 4 ⟨5757, 5765, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_119 :
    ltS50_boxOk 4 ⟨5765, 5773, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_120 :
    ltS50_boxOk 4 ⟨5773, 5781, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_121 :
    ltS50_boxOk 4 ⟨5781, 5789, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_122 :
    ltS50_boxOk 4 ⟨5789, 5797, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_123 :
    ltS50_boxOk 4 ⟨5797, 5805, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_124 :
    ltS50_boxOk 4 ⟨5805, 5813, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_125 :
    ltS50_boxOk 4 ⟨5813, 5821, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_126 :
    ltS50_boxOk 4 ⟨5821, 5829, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_127 :
    ltS50_boxOk 4 ⟨5829, 5837, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_128 :
    ltS50_boxOk 4 ⟨5837, 5845, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_129 :
    ltS50_boxOk 4 ⟨5845, 5853, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_130 :
    ltS50_boxOk 4 ⟨5853, 5861, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_131 :
    ltS50_boxOk 4 ⟨5861, 5869, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_132 :
    ltS50_boxOk 4 ⟨5869, 5877, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_133 :
    ltS50_boxOk 4 ⟨5877, 5893, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_134 :
    ltS50_boxOk 4 ⟨5893, 5909, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_135 :
    ltS50_boxOk 4 ⟨5909, 5925, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_136 :
    ltS50_boxOk 4 ⟨5925, 5941, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_137 :
    ltS50_boxOk 4 ⟨5941, 5957, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_138 :
    ltS50_boxOk 4 ⟨5957, 5973, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_139 :
    ltS50_boxOk 4 ⟨5973, 5989, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_140 :
    ltS50_boxOk 4 ⟨5989, 6005, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_141 :
    ltS50_boxOk 4 ⟨6005, 6021, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_142 :
    ltS50_boxOk 4 ⟨6021, 6037, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_143 :
    ltS50_boxOk 4 ⟨6037, 6053, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_144 :
    ltS50_boxOk 4 ⟨6053, 6069, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_145 :
    ltS50_boxOk 4 ⟨6069, 6085, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_146 :
    ltS50_boxOk 4 ⟨6085, 6101, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_147 :
    ltS50_boxOk 4 ⟨6101, 6117, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_148 :
    ltS50_boxOk 4 ⟨6117, 6133, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_149 :
    ltS50_boxOk 4 ⟨6133, 6149, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_150 :
    ltS50_boxOk 4 ⟨6149, 6165, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_151 :
    ltS50_boxOk 4 ⟨6165, 6181, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_152 :
    ltS50_boxOk 4 ⟨6181, 6197, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_153 :
    ltS50_boxOk 4 ⟨6197, 6213, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_154 :
    ltS50_boxOk 4 ⟨6213, 6229, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_155 :
    ltS50_boxOk 4 ⟨6229, 6245, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_156 :
    ltS50_boxOk 4 ⟨6245, 6261, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_157 :
    ltS50_boxOk 4 ⟨6261, 6277, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_158 :
    ltS50_boxOk 4 ⟨6277, 6293, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_159 :
    ltS50_boxOk 4 ⟨6293, 6309, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_160 :
    ltS50_boxOk 4 ⟨6309, 6325, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_161 :
    ltS50_boxOk 4 ⟨6325, 6341, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_162 :
    ltS50_boxOk 4 ⟨6341, 6357, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_163 :
    ltS50_boxOk 4 ⟨6357, 6373, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_164 :
    ltS50_boxOk 4 ⟨6373, 6389, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_165 :
    ltS50_boxOk 4 ⟨6389, 6405, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_166 :
    ltS50_boxOk 4 ⟨6405, 6421, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_167 :
    ltS50_boxOk 4 ⟨6421, 6437, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_168 :
    ltS50_boxOk 4 ⟨6437, 6453, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_169 :
    ltS50_boxOk 4 ⟨6453, 6469, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_170 :
    ltS50_boxOk 4 ⟨6469, 6485, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_171 :
    ltS50_boxOk 4 ⟨6485, 6501, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_172 :
    ltS50_boxOk 4 ⟨6501, 6517, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_173 :
    ltS50_boxOk 4 ⟨6517, 6533, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_174 :
    ltS50_boxOk 4 ⟨6533, 6549, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_175 :
    ltS50_boxOk 4 ⟨6549, 6565, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_176 :
    ltS50_boxOk 4 ⟨6565, 6581, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_177 :
    ltS50_boxOk 4 ⟨6581, 6597, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_178 :
    ltS50_boxOk 4 ⟨6597, 6613, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_179 :
    ltS50_boxOk 4 ⟨6613, 6629, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_180 :
    ltS50_boxOk 4 ⟨6629, 6645, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_181 :
    ltS50_boxOk 4 ⟨6645, 6661, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_182 :
    ltS50_boxOk 4 ⟨6661, 6677, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_183 :
    ltS50_boxOk 4 ⟨6677, 6693, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_184 :
    ltS50_boxOk 4 ⟨6693, 6709, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_185 :
    ltS50_boxOk 4 ⟨6709, 6725, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_186 :
    ltS50_boxOk 4 ⟨6725, 6741, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_187 :
    ltS50_boxOk 4 ⟨6741, 6757, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_188 :
    ltS50_boxOk 4 ⟨6757, 6773, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_189 :
    ltS50_boxOk 4 ⟨6773, 6789, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_190 :
    ltS50_boxOk 4 ⟨6789, 6805, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_191 :
    ltS50_boxOk 4 ⟨6805, 6821, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_192 :
    ltS50_boxOk 4 ⟨6821, 6837, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_193 :
    ltS50_boxOk 4 ⟨6837, 6853, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_194 :
    ltS50_boxOk 4 ⟨6853, 6869, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_195 :
    ltS50_boxOk 4 ⟨6869, 6885, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_196 :
    ltS50_boxOk 4 ⟨6885, 6901, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_197 :
    ltS50_boxOk 4 ⟨6901, 6917, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_198 :
    ltS50_boxOk 4 ⟨6917, 6933, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_199 :
    ltS50_boxOk 4 ⟨6933, 6949, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_200 :
    ltS50_boxOk 4 ⟨6949, 6965, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_201 :
    ltS50_boxOk 4 ⟨6965, 6981, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_202 :
    ltS50_boxOk 4 ⟨6981, 6997, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_203 :
    ltS50_boxOk 4 ⟨6997, 7013, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_204 :
    ltS50_boxOk 4 ⟨7013, 7029, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_205 :
    ltS50_boxOk 4 ⟨7029, 7045, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_206 :
    ltS50_boxOk 4 ⟨7045, 7061, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_207 :
    ltS50_boxOk 4 ⟨7061, 7077, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_208 :
    ltS50_boxOk 4 ⟨7077, 7093, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_209 :
    ltS50_boxOk 4 ⟨7093, 7109, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_210 :
    ltS50_boxOk 4 ⟨7109, 7125, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_211 :
    ltS50_boxOk 4 ⟨7125, 7141, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_212 :
    ltS50_boxOk 4 ⟨7141, 7157, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_213 :
    ltS50_boxOk 4 ⟨7157, 7173, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_214 :
    ltS50_boxOk 4 ⟨7173, 7189, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_215 :
    ltS50_boxOk 4 ⟨7189, 7205, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_216 :
    ltS50_boxOk 4 ⟨7205, 7221, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_217 :
    ltS50_boxOk 4 ⟨7221, 7237, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_218 :
    ltS50_boxOk 4 ⟨7237, 7253, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_219 :
    ltS50_boxOk 4 ⟨7253, 7269, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_220 :
    ltS50_boxOk 4 ⟨7269, 7285, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_221 :
    ltS50_boxOk 4 ⟨7285, 7301, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_222 :
    ltS50_boxOk 4 ⟨7301, 7317, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_223 :
    ltS50_boxOk 4 ⟨7317, 7333, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_224 :
    ltS50_boxOk 4 ⟨7333, 7349, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_225 :
    ltS50_boxOk 4 ⟨7349, 7365, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_226 :
    ltS50_boxOk 4 ⟨7365, 7381, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_227 :
    ltS50_boxOk 4 ⟨7381, 7397, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_228 :
    ltS50_boxOk 4 ⟨7397, 7413, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_229 :
    ltS50_boxOk 4 ⟨7413, 7429, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_230 :
    ltS50_boxOk 4 ⟨7429, 7445, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_231 :
    ltS50_boxOk 4 ⟨7445, 7461, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_232 :
    ltS50_boxOk 4 ⟨7461, 7477, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_233 :
    ltS50_boxOk 4 ⟨7477, 7493, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_234 :
    ltS50_boxOk 4 ⟨7493, 7509, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_235 :
    ltS50_boxOk 4 ⟨7509, 7525, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_236 :
    ltS50_boxOk 4 ⟨7525, 7541, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_237 :
    ltS50_boxOk 4 ⟨7541, 7557, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_238 :
    ltS50_boxOk 4 ⟨7557, 7573, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_239 :
    ltS50_boxOk 4 ⟨7573, 7589, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_240 :
    ltS50_boxOk 4 ⟨7589, 7605, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_241 :
    ltS50_boxOk 4 ⟨7605, 7621, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_242 :
    ltS50_boxOk 4 ⟨7621, 7637, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_243 :
    ltS50_boxOk 4 ⟨7637, 7653, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_244 :
    ltS50_boxOk 4 ⟨7653, 7669, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_245 :
    ltS50_boxOk 4 ⟨7669, 7685, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_246 :
    ltS50_boxOk 4 ⟨7685, 7701, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_247 :
    ltS50_boxOk 4 ⟨7701, 7717, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_248 :
    ltS50_boxOk 4 ⟨7717, 7733, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_249 :
    ltS50_boxOk 4 ⟨7733, 7749, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_250 :
    ltS50_boxOk 4 ⟨7749, 7765, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_251 :
    ltS50_boxOk 4 ⟨7765, 7781, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_252 :
    ltS50_boxOk 4 ⟨7781, 7797, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_253 :
    ltS50_boxOk 4 ⟨7797, 7813, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_254 :
    ltS50_boxOk 4 ⟨7813, 7829, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_255 :
    ltS50_boxOk 4 ⟨7829, 7845, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_256 :
    ltS50_boxOk 4 ⟨7845, 7861, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_257 :
    ltS50_boxOk 4 ⟨7861, 7877, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_258 :
    ltS50_boxOk 4 ⟨7877, 7909, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_259 :
    ltS50_boxOk 4 ⟨7909, 7941, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_260 :
    ltS50_boxOk 4 ⟨7941, 7973, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_261 :
    ltS50_boxOk 4 ⟨7973, 8005, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_262 :
    ltS50_boxOk 4 ⟨8005, 8037, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_263 :
    ltS50_boxOk 4 ⟨8037, 8069, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_264 :
    ltS50_boxOk 4 ⟨8069, 8101, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_265 :
    ltS50_boxOk 4 ⟨8101, 8133, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_266 :
    ltS50_boxOk 4 ⟨8133, 8165, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_267 :
    ltS50_boxOk 4 ⟨8165, 8197, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_268 :
    ltS50_boxOk 4 ⟨8197, 8229, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_269 :
    ltS50_boxOk 4 ⟨8229, 8261, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_270 :
    ltS50_boxOk 4 ⟨8261, 8293, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_271 :
    ltS50_boxOk 4 ⟨8293, 8325, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_272 :
    ltS50_boxOk 4 ⟨8325, 8357, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_273 :
    ltS50_boxOk 4 ⟨8357, 8389, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_274 :
    ltS50_boxOk 4 ⟨8389, 8421, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_275 :
    ltS50_boxOk 4 ⟨8421, 8453, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_276 :
    ltS50_boxOk 4 ⟨8453, 8485, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_277 :
    ltS50_boxOk 4 ⟨8485, 8517, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_278 :
    ltS50_boxOk 4 ⟨8517, 8549, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_279 :
    ltS50_boxOk 4 ⟨8549, 8581, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_280 :
    ltS50_boxOk 4 ⟨8581, 8613, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_281 :
    ltS50_boxOk 4 ⟨8613, 8645, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_282 :
    ltS50_boxOk 4 ⟨8645, 8677, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_283 :
    ltS50_boxOk 4 ⟨8677, 8709, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_284 :
    ltS50_boxOk 4 ⟨8709, 8773, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_285 :
    ltS50_boxOk 4 ⟨8773, 8837, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_286 :
    ltS50_boxOk 4 ⟨8837, 8901, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_287 :
    ltS50_boxOk 4 ⟨8901, 8965, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_288 :
    ltS50_boxOk 4 ⟨8965, 9029, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_289 :
    ltS50_boxOk 4 ⟨9029, 9093, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_290 :
    ltS50_boxOk 4 ⟨9093, 9157, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_291 :
    ltS50_boxOk 4 ⟨9157, 9221, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_292 :
    ltS50_boxOk 4 ⟨9221, 9285, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_293 :
    ltS50_boxOk 4 ⟨9285, 9349, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_294 :
    ltS50_boxOk 4 ⟨9349, 9413, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_295 :
    ltS50_boxOk 4 ⟨9413, 9477, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_296 :
    ltS50_boxOk 4 ⟨9477, 9541, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_297 :
    ltS50_boxOk 4 ⟨9541, 9605, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_298 :
    ltS50_boxOk 4 ⟨9605, 9669, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_299 :
    ltS50_boxOk 4 ⟨9669, 9733, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_300 :
    ltS50_boxOk 4 ⟨9733, 9797, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_301 :
    ltS50_boxOk 4 ⟨9797, 9861, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_302 :
    ltS50_boxOk 4 ⟨9861, 9925, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_303 :
    ltS50_boxOk 4 ⟨9925, 9989, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_304 :
    ltS50_boxOk 4 ⟨9989, 10117, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_305 :
    ltS50_boxOk 4 ⟨10117, 10245, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_306 :
    ltS50_boxOk 4 ⟨10245, 10373, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_307 :
    ltS50_boxOk 4 ⟨10373, 10501, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_308 :
    ltS50_boxOk 4 ⟨10501, 10629, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_309 :
    ltS50_boxOk 4 ⟨10629, 10757, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_310 :
    ltS50_boxOk 4 ⟨10757, 10885, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_311 :
    ltS50_boxOk 4 ⟨10885, 11013, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_312 :
    ltS50_boxOk 4 ⟨11013, 11141, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_313 :
    ltS50_boxOk 4 ⟨11141, 11269, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_314 :
    ltS50_boxOk 4 ⟨11269, 11397, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_315 :
    ltS50_boxOk 4 ⟨11397, 11525, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_316 :
    ltS50_boxOk 4 ⟨11525, 11653, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_317 :
    ltS50_boxOk 4 ⟨11653, 11781, 1024, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_318 :
    ltS50_boxOk 4 ⟨11781, 11909, 1024, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_319 :
    ltS50_boxOk 4 ⟨11909, 12037, 1024, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_320 :
    ltS50_boxOk 4 ⟨12037, 12165, 1024, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_321 :
    ltS50_boxOk 4 ⟨12165, 12421, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_322 :
    ltS50_boxOk 4 ⟨12421, 12677, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_323 :
    ltS50_boxOk 4 ⟨12677, 12933, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_324 :
    ltS50_boxOk 4 ⟨12933, 13189, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_325 :
    ltS50_boxOk 4 ⟨13189, 13445, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_326 :
    ltS50_boxOk 4 ⟨13445, 13701, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_327 :
    ltS50_boxOk 4 ⟨13701, 13957, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_328 :
    ltS50_boxOk 4 ⟨13957, 14213, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_329 :
    ltS50_boxOk 4 ⟨14213, 14469, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_330 :
    ltS50_boxOk 4 ⟨14469, 14725, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_331 :
    ltS50_boxOk 4 ⟨14725, 14981, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_332 :
    ltS50_boxOk 4 ⟨14981, 15237, 1024, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_333 :
    ltS50_boxOk 4 ⟨15237, 15493, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_334 :
    ltS50_boxOk 4 ⟨15493, 15749, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_335 :
    ltS50_boxOk 4 ⟨15749, 16261, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_336 :
    ltS50_boxOk 4 ⟨16261, 16773, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_337 :
    ltS50_boxOk 4 ⟨16773, 17285, 1024, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_338 :
    ltS50_boxOk 4 ⟨17285, 17797, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_339 :
    ltS50_boxOk 4 ⟨17797, 18309, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_340 :
    ltS50_boxOk 4 ⟨18309, 18821, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_341 :
    ltS50_boxOk 4 ⟨18821, 19333, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_342 :
    ltS50_boxOk 4 ⟨19333, 19845, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_343 :
    ltS50_boxOk 4 ⟨19845, 20357, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_344 :
    ltS50_boxOk 4 ⟨20357, 20869, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_345 :
    ltS50_boxOk 4 ⟨20869, 21381, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_346 :
    ltS50_boxOk 4 ⟨21381, 21893, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_347 :
    ltS50_boxOk 4 ⟨21893, 22405, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_348 :
    ltS50_boxOk 4 ⟨22405, 23429, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_349 :
    ltS50_boxOk 4 ⟨23429, 24453, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_350 :
    ltS50_boxOk 4 ⟨24453, 25477, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_351 :
    ltS50_boxOk 4 ⟨25477, 26501, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_352 :
    ltS50_boxOk 4 ⟨26501, 27525, 1024, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_353 :
    ltS50_boxOk 4 ⟨27525, 28549, 1024, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_354 :
    ltS50_boxOk 4 ⟨28549, 29573, 1024, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_355 :
    ltS50_boxOk 4 ⟨29573, 30597, 1024, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_356 :
    ltS50_boxOk 4 ⟨30597, 31621, 1024, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_357 :
    ltS50_boxOk 4 ⟨31621, 32645, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_358 :
    ltS50_boxOk 4 ⟨32645, 33669, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_359 :
    ltS50_boxOk 4 ⟨33669, 35717, 1024, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_360 :
    ltS50_boxOk 4 ⟨35717, 37765, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_361 :
    ltS50_boxOk 4 ⟨37765, 39813, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_362 :
    ltS50_boxOk 4 ⟨39813, 41861, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_363 :
    ltS50_boxOk 4 ⟨41861, 43909, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_364 :
    ltS50_boxOk 4 ⟨43909, 45957, 1024, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_365 :
    ltS50_boxOk 4 ⟨45957, 48005, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_366 :
    ltS50_boxOk 4 ⟨48005, 50053, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_367 :
    ltS50_boxOk 4 ⟨50053, 52101, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_368 :
    ltS50_boxOk 4 ⟨52101, 54149, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_369 :
    ltS50_boxOk 4 ⟨54149, 56197, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_370 :
    ltS50_boxOk 4 ⟨56197, 60293, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_371 :
    ltS50_boxOk 4 ⟨60293, 61440, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      5325 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      5 1 (ltS50_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_59 <|
  hr
private theorem ltS50_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      5773 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      5325 1024 (ltS50_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_119 <|
  hr
private theorem ltS50_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      6629 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      5773 1024 (ltS50_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_179 <|
  hr
private theorem ltS50_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      7589 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      6629 1024 (ltS50_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_239 <|
  hr
private theorem ltS50_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      9733 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      7589 1024 (ltS50_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_299 <|
  hr
private theorem ltS50_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      35717 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      9733 1024 (ltS50_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_359 <|
  hr
private theorem ltS50_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      35717 1024 ltS50_sp4_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp4_371 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS50_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      4 60 1
      5 1 ltS50_sp4_boxes = true :=
  ltS50_sp4_ok_s0 <|
  ltS50_sp4_ok_s1 <|
  ltS50_sp4_ok_s2 <|
  ltS50_sp4_ok_s3 <|
  ltS50_sp4_ok_s4 <|
  ltS50_sp4_ok_s5 <|
  ltS50_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
