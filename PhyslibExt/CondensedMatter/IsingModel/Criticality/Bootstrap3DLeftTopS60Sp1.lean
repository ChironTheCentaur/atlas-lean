/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS60Core

/-!
# Single Spin Chunk 1 for `[0.51500, 0.51530] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS60` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS60_sp4_0 :
    ltS60_boxOk 4 ⟨5120, 5121, 1024, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_1 :
    ltS60_boxOk 4 ⟨5121, 5123, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_2 :
    ltS60_boxOk 4 ⟨5123, 5125, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_3 :
    ltS60_boxOk 4 ⟨5125, 5129, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_4 :
    ltS60_boxOk 4 ⟨5129, 5133, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_5 :
    ltS60_boxOk 4 ⟨5133, 5137, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_6 :
    ltS60_boxOk 4 ⟨5137, 5141, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_7 :
    ltS60_boxOk 4 ⟨5141, 5145, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_8 :
    ltS60_boxOk 4 ⟨5145, 5149, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_9 :
    ltS60_boxOk 4 ⟨5149, 5153, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_10 :
    ltS60_boxOk 4 ⟨5153, 5157, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_11 :
    ltS60_boxOk 4 ⟨5157, 5161, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_12 :
    ltS60_boxOk 4 ⟨5161, 5165, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_13 :
    ltS60_boxOk 4 ⟨5165, 5169, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_14 :
    ltS60_boxOk 4 ⟨5169, 5173, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_15 :
    ltS60_boxOk 4 ⟨5173, 5177, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_16 :
    ltS60_boxOk 4 ⟨5177, 5185, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_17 :
    ltS60_boxOk 4 ⟨5185, 5193, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_18 :
    ltS60_boxOk 4 ⟨5193, 5201, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_19 :
    ltS60_boxOk 4 ⟨5201, 5209, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_20 :
    ltS60_boxOk 4 ⟨5209, 5217, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_21 :
    ltS60_boxOk 4 ⟨5217, 5225, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_22 :
    ltS60_boxOk 4 ⟨5225, 5233, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_23 :
    ltS60_boxOk 4 ⟨5233, 5241, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_24 :
    ltS60_boxOk 4 ⟨5241, 5249, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_25 :
    ltS60_boxOk 4 ⟨5249, 5257, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_26 :
    ltS60_boxOk 4 ⟨5257, 5265, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_27 :
    ltS60_boxOk 4 ⟨5265, 5273, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_28 :
    ltS60_boxOk 4 ⟨5273, 5281, 1024, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_29 :
    ltS60_boxOk 4 ⟨5281, 5285, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_30 :
    ltS60_boxOk 4 ⟨5285, 5289, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_31 :
    ltS60_boxOk 4 ⟨5289, 5293, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_32 :
    ltS60_boxOk 4 ⟨5293, 5297, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_33 :
    ltS60_boxOk 4 ⟨5297, 5301, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_34 :
    ltS60_boxOk 4 ⟨5301, 5305, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_35 :
    ltS60_boxOk 4 ⟨5305, 5309, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_36 :
    ltS60_boxOk 4 ⟨5309, 5313, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_37 :
    ltS60_boxOk 4 ⟨5313, 5317, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_38 :
    ltS60_boxOk 4 ⟨5317, 5321, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_39 :
    ltS60_boxOk 4 ⟨5321, 5325, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_40 :
    ltS60_boxOk 4 ⟨5325, 5329, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_41 :
    ltS60_boxOk 4 ⟨5329, 5333, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_42 :
    ltS60_boxOk 4 ⟨5333, 5337, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_43 :
    ltS60_boxOk 4 ⟨5337, 5341, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_44 :
    ltS60_boxOk 4 ⟨5341, 5345, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_45 :
    ltS60_boxOk 4 ⟨5345, 5349, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_46 :
    ltS60_boxOk 4 ⟨5349, 5353, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_47 :
    ltS60_boxOk 4 ⟨5353, 5357, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_48 :
    ltS60_boxOk 4 ⟨5357, 5361, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_49 :
    ltS60_boxOk 4 ⟨5361, 5365, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_50 :
    ltS60_boxOk 4 ⟨5365, 5369, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_51 :
    ltS60_boxOk 4 ⟨5369, 5373, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_52 :
    ltS60_boxOk 4 ⟨5373, 5377, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_53 :
    ltS60_boxOk 4 ⟨5377, 5381, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_54 :
    ltS60_boxOk 4 ⟨5381, 5385, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_55 :
    ltS60_boxOk 4 ⟨5385, 5389, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_56 :
    ltS60_boxOk 4 ⟨5389, 5393, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_57 :
    ltS60_boxOk 4 ⟨5393, 5397, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_58 :
    ltS60_boxOk 4 ⟨5397, 5401, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_59 :
    ltS60_boxOk 4 ⟨5401, 5405, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_60 :
    ltS60_boxOk 4 ⟨5405, 5409, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_61 :
    ltS60_boxOk 4 ⟨5409, 5413, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_62 :
    ltS60_boxOk 4 ⟨5413, 5417, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_63 :
    ltS60_boxOk 4 ⟨5417, 5421, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_64 :
    ltS60_boxOk 4 ⟨5421, 5425, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_65 :
    ltS60_boxOk 4 ⟨5425, 5429, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_66 :
    ltS60_boxOk 4 ⟨5429, 5433, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_67 :
    ltS60_boxOk 4 ⟨5433, 5437, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_68 :
    ltS60_boxOk 4 ⟨5437, 5441, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_69 :
    ltS60_boxOk 4 ⟨5441, 5445, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_70 :
    ltS60_boxOk 4 ⟨5445, 5449, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_71 :
    ltS60_boxOk 4 ⟨5449, 5453, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_72 :
    ltS60_boxOk 4 ⟨5453, 5457, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_73 :
    ltS60_boxOk 4 ⟨5457, 5461, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_74 :
    ltS60_boxOk 4 ⟨5461, 5465, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_75 :
    ltS60_boxOk 4 ⟨5465, 5469, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_76 :
    ltS60_boxOk 4 ⟨5469, 5473, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_77 :
    ltS60_boxOk 4 ⟨5473, 5477, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_78 :
    ltS60_boxOk 4 ⟨5477, 5481, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_79 :
    ltS60_boxOk 4 ⟨5481, 5485, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_80 :
    ltS60_boxOk 4 ⟨5485, 5489, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_81 :
    ltS60_boxOk 4 ⟨5489, 5493, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_82 :
    ltS60_boxOk 4 ⟨5493, 5497, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_83 :
    ltS60_boxOk 4 ⟨5497, 5501, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_84 :
    ltS60_boxOk 4 ⟨5501, 5505, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_85 :
    ltS60_boxOk 4 ⟨5505, 5509, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_86 :
    ltS60_boxOk 4 ⟨5509, 5513, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_87 :
    ltS60_boxOk 4 ⟨5513, 5517, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_88 :
    ltS60_boxOk 4 ⟨5517, 5521, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_89 :
    ltS60_boxOk 4 ⟨5521, 5525, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_90 :
    ltS60_boxOk 4 ⟨5525, 5529, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_91 :
    ltS60_boxOk 4 ⟨5529, 5537, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_92 :
    ltS60_boxOk 4 ⟨5537, 5545, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_93 :
    ltS60_boxOk 4 ⟨5545, 5553, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_94 :
    ltS60_boxOk 4 ⟨5553, 5561, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_95 :
    ltS60_boxOk 4 ⟨5561, 5569, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_96 :
    ltS60_boxOk 4 ⟨5569, 5577, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_97 :
    ltS60_boxOk 4 ⟨5577, 5585, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_98 :
    ltS60_boxOk 4 ⟨5585, 5593, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_99 :
    ltS60_boxOk 4 ⟨5593, 5601, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_100 :
    ltS60_boxOk 4 ⟨5601, 5609, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_101 :
    ltS60_boxOk 4 ⟨5609, 5617, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_102 :
    ltS60_boxOk 4 ⟨5617, 5625, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_103 :
    ltS60_boxOk 4 ⟨5625, 5633, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_104 :
    ltS60_boxOk 4 ⟨5633, 5641, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_105 :
    ltS60_boxOk 4 ⟨5641, 5649, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_106 :
    ltS60_boxOk 4 ⟨5649, 5657, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_107 :
    ltS60_boxOk 4 ⟨5657, 5665, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_108 :
    ltS60_boxOk 4 ⟨5665, 5673, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_109 :
    ltS60_boxOk 4 ⟨5673, 5681, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_110 :
    ltS60_boxOk 4 ⟨5681, 5689, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_111 :
    ltS60_boxOk 4 ⟨5689, 5697, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_112 :
    ltS60_boxOk 4 ⟨5697, 5705, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_113 :
    ltS60_boxOk 4 ⟨5705, 5713, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_114 :
    ltS60_boxOk 4 ⟨5713, 5721, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_115 :
    ltS60_boxOk 4 ⟨5721, 5729, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_116 :
    ltS60_boxOk 4 ⟨5729, 5737, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_117 :
    ltS60_boxOk 4 ⟨5737, 5745, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_118 :
    ltS60_boxOk 4 ⟨5745, 5753, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_119 :
    ltS60_boxOk 4 ⟨5753, 5761, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_120 :
    ltS60_boxOk 4 ⟨5761, 5769, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_121 :
    ltS60_boxOk 4 ⟨5769, 5777, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_122 :
    ltS60_boxOk 4 ⟨5777, 5785, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_123 :
    ltS60_boxOk 4 ⟨5785, 5793, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_124 :
    ltS60_boxOk 4 ⟨5793, 5801, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_125 :
    ltS60_boxOk 4 ⟨5801, 5817, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_126 :
    ltS60_boxOk 4 ⟨5817, 5833, 1024, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_127 :
    ltS60_boxOk 4 ⟨5833, 5849, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_128 :
    ltS60_boxOk 4 ⟨5849, 5865, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_129 :
    ltS60_boxOk 4 ⟨5865, 5881, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_130 :
    ltS60_boxOk 4 ⟨5881, 5897, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_131 :
    ltS60_boxOk 4 ⟨5897, 5913, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_132 :
    ltS60_boxOk 4 ⟨5913, 5929, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_133 :
    ltS60_boxOk 4 ⟨5929, 5945, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_134 :
    ltS60_boxOk 4 ⟨5945, 5961, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_135 :
    ltS60_boxOk 4 ⟨5961, 5977, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_136 :
    ltS60_boxOk 4 ⟨5977, 5993, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_137 :
    ltS60_boxOk 4 ⟨5993, 6009, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_138 :
    ltS60_boxOk 4 ⟨6009, 6025, 1024, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_139 :
    ltS60_boxOk 4 ⟨6025, 6041, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_140 :
    ltS60_boxOk 4 ⟨6041, 6057, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_141 :
    ltS60_boxOk 4 ⟨6057, 6073, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_142 :
    ltS60_boxOk 4 ⟨6073, 6089, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_143 :
    ltS60_boxOk 4 ⟨6089, 6105, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_144 :
    ltS60_boxOk 4 ⟨6105, 6121, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_145 :
    ltS60_boxOk 4 ⟨6121, 6137, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_146 :
    ltS60_boxOk 4 ⟨6137, 6153, 1024, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_147 :
    ltS60_boxOk 4 ⟨6153, 6169, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_148 :
    ltS60_boxOk 4 ⟨6169, 6185, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_149 :
    ltS60_boxOk 4 ⟨6185, 6201, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_150 :
    ltS60_boxOk 4 ⟨6201, 6217, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_151 :
    ltS60_boxOk 4 ⟨6217, 6233, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_152 :
    ltS60_boxOk 4 ⟨6233, 6249, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_153 :
    ltS60_boxOk 4 ⟨6249, 6265, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_154 :
    ltS60_boxOk 4 ⟨6265, 6281, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_155 :
    ltS60_boxOk 4 ⟨6281, 6297, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_156 :
    ltS60_boxOk 4 ⟨6297, 6313, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_157 :
    ltS60_boxOk 4 ⟨6313, 6329, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_158 :
    ltS60_boxOk 4 ⟨6329, 6345, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_159 :
    ltS60_boxOk 4 ⟨6345, 6361, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_160 :
    ltS60_boxOk 4 ⟨6361, 6377, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_161 :
    ltS60_boxOk 4 ⟨6377, 6393, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_162 :
    ltS60_boxOk 4 ⟨6393, 6409, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_163 :
    ltS60_boxOk 4 ⟨6409, 6425, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_164 :
    ltS60_boxOk 4 ⟨6425, 6441, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_165 :
    ltS60_boxOk 4 ⟨6441, 6457, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_166 :
    ltS60_boxOk 4 ⟨6457, 6473, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_167 :
    ltS60_boxOk 4 ⟨6473, 6489, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_168 :
    ltS60_boxOk 4 ⟨6489, 6505, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_169 :
    ltS60_boxOk 4 ⟨6505, 6521, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_170 :
    ltS60_boxOk 4 ⟨6521, 6537, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_171 :
    ltS60_boxOk 4 ⟨6537, 6553, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_172 :
    ltS60_boxOk 4 ⟨6553, 6569, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_173 :
    ltS60_boxOk 4 ⟨6569, 6585, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_174 :
    ltS60_boxOk 4 ⟨6585, 6601, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_175 :
    ltS60_boxOk 4 ⟨6601, 6617, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_176 :
    ltS60_boxOk 4 ⟨6617, 6633, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_177 :
    ltS60_boxOk 4 ⟨6633, 6649, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_178 :
    ltS60_boxOk 4 ⟨6649, 6665, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_179 :
    ltS60_boxOk 4 ⟨6665, 6681, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_180 :
    ltS60_boxOk 4 ⟨6681, 6697, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_181 :
    ltS60_boxOk 4 ⟨6697, 6713, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_182 :
    ltS60_boxOk 4 ⟨6713, 6729, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_183 :
    ltS60_boxOk 4 ⟨6729, 6745, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_184 :
    ltS60_boxOk 4 ⟨6745, 6761, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_185 :
    ltS60_boxOk 4 ⟨6761, 6777, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_186 :
    ltS60_boxOk 4 ⟨6777, 6793, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_187 :
    ltS60_boxOk 4 ⟨6793, 6809, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_188 :
    ltS60_boxOk 4 ⟨6809, 6825, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_189 :
    ltS60_boxOk 4 ⟨6825, 6841, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_190 :
    ltS60_boxOk 4 ⟨6841, 6857, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_191 :
    ltS60_boxOk 4 ⟨6857, 6873, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_192 :
    ltS60_boxOk 4 ⟨6873, 6889, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_193 :
    ltS60_boxOk 4 ⟨6889, 6905, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_194 :
    ltS60_boxOk 4 ⟨6905, 6921, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_195 :
    ltS60_boxOk 4 ⟨6921, 6937, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_196 :
    ltS60_boxOk 4 ⟨6937, 6953, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_197 :
    ltS60_boxOk 4 ⟨6953, 6969, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_198 :
    ltS60_boxOk 4 ⟨6969, 6985, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_199 :
    ltS60_boxOk 4 ⟨6985, 7001, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_200 :
    ltS60_boxOk 4 ⟨7001, 7017, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_201 :
    ltS60_boxOk 4 ⟨7017, 7033, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_202 :
    ltS60_boxOk 4 ⟨7033, 7049, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_203 :
    ltS60_boxOk 4 ⟨7049, 7065, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_204 :
    ltS60_boxOk 4 ⟨7065, 7081, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_205 :
    ltS60_boxOk 4 ⟨7081, 7097, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_206 :
    ltS60_boxOk 4 ⟨7097, 7113, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_207 :
    ltS60_boxOk 4 ⟨7113, 7129, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_208 :
    ltS60_boxOk 4 ⟨7129, 7145, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_209 :
    ltS60_boxOk 4 ⟨7145, 7161, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_210 :
    ltS60_boxOk 4 ⟨7161, 7177, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_211 :
    ltS60_boxOk 4 ⟨7177, 7193, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_212 :
    ltS60_boxOk 4 ⟨7193, 7209, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_213 :
    ltS60_boxOk 4 ⟨7209, 7225, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_214 :
    ltS60_boxOk 4 ⟨7225, 7241, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_215 :
    ltS60_boxOk 4 ⟨7241, 7257, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_216 :
    ltS60_boxOk 4 ⟨7257, 7273, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_217 :
    ltS60_boxOk 4 ⟨7273, 7289, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_218 :
    ltS60_boxOk 4 ⟨7289, 7305, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_219 :
    ltS60_boxOk 4 ⟨7305, 7321, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_220 :
    ltS60_boxOk 4 ⟨7321, 7337, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_221 :
    ltS60_boxOk 4 ⟨7337, 7353, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_222 :
    ltS60_boxOk 4 ⟨7353, 7369, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_223 :
    ltS60_boxOk 4 ⟨7369, 7385, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_224 :
    ltS60_boxOk 4 ⟨7385, 7401, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_225 :
    ltS60_boxOk 4 ⟨7401, 7417, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_226 :
    ltS60_boxOk 4 ⟨7417, 7433, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_227 :
    ltS60_boxOk 4 ⟨7433, 7449, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_228 :
    ltS60_boxOk 4 ⟨7449, 7465, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_229 :
    ltS60_boxOk 4 ⟨7465, 7481, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_230 :
    ltS60_boxOk 4 ⟨7481, 7497, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_231 :
    ltS60_boxOk 4 ⟨7497, 7513, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_232 :
    ltS60_boxOk 4 ⟨7513, 7529, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_233 :
    ltS60_boxOk 4 ⟨7529, 7545, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_234 :
    ltS60_boxOk 4 ⟨7545, 7561, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_235 :
    ltS60_boxOk 4 ⟨7561, 7577, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_236 :
    ltS60_boxOk 4 ⟨7577, 7593, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_237 :
    ltS60_boxOk 4 ⟨7593, 7609, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_238 :
    ltS60_boxOk 4 ⟨7609, 7625, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_239 :
    ltS60_boxOk 4 ⟨7625, 7641, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_240 :
    ltS60_boxOk 4 ⟨7641, 7657, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_241 :
    ltS60_boxOk 4 ⟨7657, 7673, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_242 :
    ltS60_boxOk 4 ⟨7673, 7689, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_243 :
    ltS60_boxOk 4 ⟨7689, 7705, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_244 :
    ltS60_boxOk 4 ⟨7705, 7721, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_245 :
    ltS60_boxOk 4 ⟨7721, 7737, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_246 :
    ltS60_boxOk 4 ⟨7737, 7753, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_247 :
    ltS60_boxOk 4 ⟨7753, 7769, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_248 :
    ltS60_boxOk 4 ⟨7769, 7785, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_249 :
    ltS60_boxOk 4 ⟨7785, 7801, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_250 :
    ltS60_boxOk 4 ⟨7801, 7817, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_251 :
    ltS60_boxOk 4 ⟨7817, 7833, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_252 :
    ltS60_boxOk 4 ⟨7833, 7849, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_253 :
    ltS60_boxOk 4 ⟨7849, 7865, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_254 :
    ltS60_boxOk 4 ⟨7865, 7881, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_255 :
    ltS60_boxOk 4 ⟨7881, 7897, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_256 :
    ltS60_boxOk 4 ⟨7897, 7913, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_257 :
    ltS60_boxOk 4 ⟨7913, 7929, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_258 :
    ltS60_boxOk 4 ⟨7929, 7945, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_259 :
    ltS60_boxOk 4 ⟨7945, 7961, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_260 :
    ltS60_boxOk 4 ⟨7961, 7977, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_261 :
    ltS60_boxOk 4 ⟨7977, 7993, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_262 :
    ltS60_boxOk 4 ⟨7993, 8009, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_263 :
    ltS60_boxOk 4 ⟨8009, 8025, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_264 :
    ltS60_boxOk 4 ⟨8025, 8041, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_265 :
    ltS60_boxOk 4 ⟨8041, 8057, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_266 :
    ltS60_boxOk 4 ⟨8057, 8073, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_267 :
    ltS60_boxOk 4 ⟨8073, 8089, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_268 :
    ltS60_boxOk 4 ⟨8089, 8105, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_269 :
    ltS60_boxOk 4 ⟨8105, 8121, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_270 :
    ltS60_boxOk 4 ⟨8121, 8137, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_271 :
    ltS60_boxOk 4 ⟨8137, 8153, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_272 :
    ltS60_boxOk 4 ⟨8153, 8169, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_273 :
    ltS60_boxOk 4 ⟨8169, 8185, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_274 :
    ltS60_boxOk 4 ⟨8185, 8201, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_275 :
    ltS60_boxOk 4 ⟨8201, 8217, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_276 :
    ltS60_boxOk 4 ⟨8217, 8233, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_277 :
    ltS60_boxOk 4 ⟨8233, 8249, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_278 :
    ltS60_boxOk 4 ⟨8249, 8265, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_279 :
    ltS60_boxOk 4 ⟨8265, 8281, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_280 :
    ltS60_boxOk 4 ⟨8281, 8297, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_281 :
    ltS60_boxOk 4 ⟨8297, 8313, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_282 :
    ltS60_boxOk 4 ⟨8313, 8329, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_283 :
    ltS60_boxOk 4 ⟨8329, 8345, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_284 :
    ltS60_boxOk 4 ⟨8345, 8361, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_285 :
    ltS60_boxOk 4 ⟨8361, 8377, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_286 :
    ltS60_boxOk 4 ⟨8377, 8393, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_287 :
    ltS60_boxOk 4 ⟨8393, 8409, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_288 :
    ltS60_boxOk 4 ⟨8409, 8441, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_289 :
    ltS60_boxOk 4 ⟨8441, 8473, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_290 :
    ltS60_boxOk 4 ⟨8473, 8505, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_291 :
    ltS60_boxOk 4 ⟨8505, 8537, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_292 :
    ltS60_boxOk 4 ⟨8537, 8569, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_293 :
    ltS60_boxOk 4 ⟨8569, 8601, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_294 :
    ltS60_boxOk 4 ⟨8601, 8633, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_295 :
    ltS60_boxOk 4 ⟨8633, 8665, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_296 :
    ltS60_boxOk 4 ⟨8665, 8697, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_297 :
    ltS60_boxOk 4 ⟨8697, 8729, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_298 :
    ltS60_boxOk 4 ⟨8729, 8761, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_299 :
    ltS60_boxOk 4 ⟨8761, 8793, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_300 :
    ltS60_boxOk 4 ⟨8793, 8825, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_301 :
    ltS60_boxOk 4 ⟨8825, 8857, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_302 :
    ltS60_boxOk 4 ⟨8857, 8889, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_303 :
    ltS60_boxOk 4 ⟨8889, 8921, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_304 :
    ltS60_boxOk 4 ⟨8921, 8953, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_305 :
    ltS60_boxOk 4 ⟨8953, 8985, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_306 :
    ltS60_boxOk 4 ⟨8985, 9017, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_307 :
    ltS60_boxOk 4 ⟨9017, 9049, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_308 :
    ltS60_boxOk 4 ⟨9049, 9081, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_309 :
    ltS60_boxOk 4 ⟨9081, 9113, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_310 :
    ltS60_boxOk 4 ⟨9113, 9145, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_311 :
    ltS60_boxOk 4 ⟨9145, 9177, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_312 :
    ltS60_boxOk 4 ⟨9177, 9209, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_313 :
    ltS60_boxOk 4 ⟨9209, 9273, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_314 :
    ltS60_boxOk 4 ⟨9273, 9337, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_315 :
    ltS60_boxOk 4 ⟨9337, 9401, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_316 :
    ltS60_boxOk 4 ⟨9401, 9465, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_317 :
    ltS60_boxOk 4 ⟨9465, 9529, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_318 :
    ltS60_boxOk 4 ⟨9529, 9593, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_319 :
    ltS60_boxOk 4 ⟨9593, 9657, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_320 :
    ltS60_boxOk 4 ⟨9657, 9721, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_321 :
    ltS60_boxOk 4 ⟨9721, 9785, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_322 :
    ltS60_boxOk 4 ⟨9785, 9849, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_323 :
    ltS60_boxOk 4 ⟨9849, 9913, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_324 :
    ltS60_boxOk 4 ⟨9913, 9977, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_325 :
    ltS60_boxOk 4 ⟨9977, 10041, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_326 :
    ltS60_boxOk 4 ⟨10041, 10105, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_327 :
    ltS60_boxOk 4 ⟨10105, 10169, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_328 :
    ltS60_boxOk 4 ⟨10169, 10233, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_329 :
    ltS60_boxOk 4 ⟨10233, 10297, 1024, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_330 :
    ltS60_boxOk 4 ⟨10297, 10361, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_331 :
    ltS60_boxOk 4 ⟨10361, 10425, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_332 :
    ltS60_boxOk 4 ⟨10425, 10489, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_333 :
    ltS60_boxOk 4 ⟨10489, 10553, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_334 :
    ltS60_boxOk 4 ⟨10553, 10617, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_335 :
    ltS60_boxOk 4 ⟨10617, 10745, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_336 :
    ltS60_boxOk 4 ⟨10745, 10873, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_337 :
    ltS60_boxOk 4 ⟨10873, 11001, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_338 :
    ltS60_boxOk 4 ⟨11001, 11129, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_339 :
    ltS60_boxOk 4 ⟨11129, 11257, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_340 :
    ltS60_boxOk 4 ⟨11257, 11385, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_341 :
    ltS60_boxOk 4 ⟨11385, 11513, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_342 :
    ltS60_boxOk 4 ⟨11513, 11641, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_343 :
    ltS60_boxOk 4 ⟨11641, 11769, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_344 :
    ltS60_boxOk 4 ⟨11769, 11897, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_345 :
    ltS60_boxOk 4 ⟨11897, 12025, 1024, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_346 :
    ltS60_boxOk 4 ⟨12025, 12153, 1024, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_347 :
    ltS60_boxOk 4 ⟨12153, 12281, 1024, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_348 :
    ltS60_boxOk 4 ⟨12281, 12409, 1024, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_349 :
    ltS60_boxOk 4 ⟨12409, 12537, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_350 :
    ltS60_boxOk 4 ⟨12537, 12665, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_351 :
    ltS60_boxOk 4 ⟨12665, 12793, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_352 :
    ltS60_boxOk 4 ⟨12793, 12921, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_353 :
    ltS60_boxOk 4 ⟨12921, 13049, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_354 :
    ltS60_boxOk 4 ⟨13049, 13305, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_355 :
    ltS60_boxOk 4 ⟨13305, 13561, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_356 :
    ltS60_boxOk 4 ⟨13561, 13817, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_357 :
    ltS60_boxOk 4 ⟨13817, 14073, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_358 :
    ltS60_boxOk 4 ⟨14073, 14329, 1024, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_359 :
    ltS60_boxOk 4 ⟨14329, 14585, 1024, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_360 :
    ltS60_boxOk 4 ⟨14585, 14841, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_361 :
    ltS60_boxOk 4 ⟨14841, 15097, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_362 :
    ltS60_boxOk 4 ⟨15097, 15353, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_363 :
    ltS60_boxOk 4 ⟨15353, 15609, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_364 :
    ltS60_boxOk 4 ⟨15609, 15865, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_365 :
    ltS60_boxOk 4 ⟨15865, 16121, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_366 :
    ltS60_boxOk 4 ⟨16121, 16377, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_367 :
    ltS60_boxOk 4 ⟨16377, 16633, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_368 :
    ltS60_boxOk 4 ⟨16633, 16889, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_369 :
    ltS60_boxOk 4 ⟨16889, 17145, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_370 :
    ltS60_boxOk 4 ⟨17145, 17401, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_371 :
    ltS60_boxOk 4 ⟨17401, 17913, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_372 :
    ltS60_boxOk 4 ⟨17913, 18425, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_373 :
    ltS60_boxOk 4 ⟨18425, 18937, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_374 :
    ltS60_boxOk 4 ⟨18937, 19449, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_375 :
    ltS60_boxOk 4 ⟨19449, 19961, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_376 :
    ltS60_boxOk 4 ⟨19961, 20473, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_377 :
    ltS60_boxOk 4 ⟨20473, 20985, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_378 :
    ltS60_boxOk 4 ⟨20985, 21497, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_379 :
    ltS60_boxOk 4 ⟨21497, 22009, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_380 :
    ltS60_boxOk 4 ⟨22009, 22521, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_381 :
    ltS60_boxOk 4 ⟨22521, 23033, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_382 :
    ltS60_boxOk 4 ⟨23033, 23545, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_383 :
    ltS60_boxOk 4 ⟨23545, 24057, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_384 :
    ltS60_boxOk 4 ⟨24057, 24569, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_385 :
    ltS60_boxOk 4 ⟨24569, 25081, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_386 :
    ltS60_boxOk 4 ⟨25081, 26105, 1024, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_387 :
    ltS60_boxOk 4 ⟨26105, 27129, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_388 :
    ltS60_boxOk 4 ⟨27129, 28153, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_389 :
    ltS60_boxOk 4 ⟨28153, 29177, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_390 :
    ltS60_boxOk 4 ⟨29177, 30201, 1024, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_391 :
    ltS60_boxOk 4 ⟨30201, 31225, 1024, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_392 :
    ltS60_boxOk 4 ⟨31225, 32249, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_393 :
    ltS60_boxOk 4 ⟨32249, 33273, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_394 :
    ltS60_boxOk 4 ⟨33273, 34297, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_395 :
    ltS60_boxOk 4 ⟨34297, 35321, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_396 :
    ltS60_boxOk 4 ⟨35321, 36345, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_397 :
    ltS60_boxOk 4 ⟨36345, 37369, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_398 :
    ltS60_boxOk 4 ⟨37369, 38393, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_399 :
    ltS60_boxOk 4 ⟨38393, 39417, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_400 :
    ltS60_boxOk 4 ⟨39417, 41465, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_401 :
    ltS60_boxOk 4 ⟨41465, 43513, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_402 :
    ltS60_boxOk 4 ⟨43513, 45561, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_403 :
    ltS60_boxOk 4 ⟨45561, 47609, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_404 :
    ltS60_boxOk 4 ⟨47609, 49657, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_405 :
    ltS60_boxOk 4 ⟨49657, 51705, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_406 :
    ltS60_boxOk 4 ⟨51705, 53753, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_407 :
    ltS60_boxOk 4 ⟨53753, 55801, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_408 :
    ltS60_boxOk 4 ⟨55801, 57849, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_409 :
    ltS60_boxOk 4 ⟨115698, 119289, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_410 :
    ltS60_boxOk 4 ⟨119289, 122880, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp4_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      5405 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      5 1 (ltS60_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_59 <|
  hr
private theorem ltS60_sp4_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      5761 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      5405 1024 (ltS60_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_119 <|
  hr
private theorem ltS60_sp4_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      6681 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      5761 1024 (ltS60_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_179 <|
  hr
private theorem ltS60_sp4_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      7641 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      6681 1024 (ltS60_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_239 <|
  hr
private theorem ltS60_sp4_ok_s4 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      8793 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      7641 1024 (ltS60_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_299 <|
  hr
private theorem ltS60_sp4_ok_s5 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      14585 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      8793 1024 (ltS60_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_359 <|
  hr
private theorem ltS60_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      14585 1024 ltS60_sp4_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp4_410 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS60_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      4 60 1
      5 1 ltS60_sp4_boxes = true :=
  ltS60_sp4_ok_s0 <|
  ltS60_sp4_ok_s1 <|
  ltS60_sp4_ok_s2 <|
  ltS60_sp4_ok_s3 <|
  ltS60_sp4_ok_s4 <|
  ltS60_sp4_ok_s5 <|
  ltS60_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
