/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS43Core

/-!
# Single Spin Chunk 3 for `[0.51125, 0.51185] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS43` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS43_sp8_0 :
    ltS43_boxOk 8 ⟨4608, 4609, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_1 :
    ltS43_boxOk 8 ⟨4609, 4611, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_2 :
    ltS43_boxOk 8 ⟨4611, 4615, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_3 :
    ltS43_boxOk 8 ⟨4615, 4619, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_4 :
    ltS43_boxOk 8 ⟨4619, 4627, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_5 :
    ltS43_boxOk 8 ⟨4627, 4635, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_6 :
    ltS43_boxOk 8 ⟨4635, 4643, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_7 :
    ltS43_boxOk 8 ⟨4643, 4651, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_8 :
    ltS43_boxOk 8 ⟨4651, 4659, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_9 :
    ltS43_boxOk 8 ⟨4659, 4667, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_10 :
    ltS43_boxOk 8 ⟨4667, 4675, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_11 :
    ltS43_boxOk 8 ⟨4675, 4683, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_12 :
    ltS43_boxOk 8 ⟨4683, 4691, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_13 :
    ltS43_boxOk 8 ⟨4691, 4707, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_14 :
    ltS43_boxOk 8 ⟨4707, 4723, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_15 :
    ltS43_boxOk 8 ⟨4723, 4739, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_16 :
    ltS43_boxOk 8 ⟨4739, 4755, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_17 :
    ltS43_boxOk 8 ⟨4755, 4771, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_18 :
    ltS43_boxOk 8 ⟨4771, 4787, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_19 :
    ltS43_boxOk 8 ⟨4787, 4803, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_20 :
    ltS43_boxOk 8 ⟨4803, 4819, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_21 :
    ltS43_boxOk 8 ⟨4819, 4835, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_22 :
    ltS43_boxOk 8 ⟨4835, 4851, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_23 :
    ltS43_boxOk 8 ⟨4851, 4867, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_24 :
    ltS43_boxOk 8 ⟨4867, 4883, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_25 :
    ltS43_boxOk 8 ⟨4883, 4899, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_26 :
    ltS43_boxOk 8 ⟨4899, 4915, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_27 :
    ltS43_boxOk 8 ⟨4915, 4931, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_28 :
    ltS43_boxOk 8 ⟨4931, 4947, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_29 :
    ltS43_boxOk 8 ⟨4947, 4963, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_30 :
    ltS43_boxOk 8 ⟨4963, 4979, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_31 :
    ltS43_boxOk 8 ⟨4979, 4995, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_32 :
    ltS43_boxOk 8 ⟨4995, 5011, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_33 :
    ltS43_boxOk 8 ⟨5011, 5027, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_34 :
    ltS43_boxOk 8 ⟨5027, 5043, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_35 :
    ltS43_boxOk 8 ⟨5043, 5059, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_36 :
    ltS43_boxOk 8 ⟨5059, 5075, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_37 :
    ltS43_boxOk 8 ⟨5075, 5091, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_38 :
    ltS43_boxOk 8 ⟨5091, 5107, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_39 :
    ltS43_boxOk 8 ⟨5107, 5123, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_40 :
    ltS43_boxOk 8 ⟨5123, 5139, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_41 :
    ltS43_boxOk 8 ⟨5139, 5155, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_42 :
    ltS43_boxOk 8 ⟨5155, 5171, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_43 :
    ltS43_boxOk 8 ⟨5171, 5187, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_44 :
    ltS43_boxOk 8 ⟨5187, 5203, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_45 :
    ltS43_boxOk 8 ⟨5203, 5219, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_46 :
    ltS43_boxOk 8 ⟨5219, 5235, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_47 :
    ltS43_boxOk 8 ⟨5235, 5251, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_48 :
    ltS43_boxOk 8 ⟨5251, 5267, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_49 :
    ltS43_boxOk 8 ⟨5267, 5283, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_50 :
    ltS43_boxOk 8 ⟨5283, 5299, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_51 :
    ltS43_boxOk 8 ⟨5299, 5315, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_52 :
    ltS43_boxOk 8 ⟨5315, 5331, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_53 :
    ltS43_boxOk 8 ⟨5331, 5347, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_54 :
    ltS43_boxOk 8 ⟨5347, 5363, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_55 :
    ltS43_boxOk 8 ⟨5363, 5379, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_56 :
    ltS43_boxOk 8 ⟨5379, 5395, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_57 :
    ltS43_boxOk 8 ⟨5395, 5411, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_58 :
    ltS43_boxOk 8 ⟨5411, 5427, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_59 :
    ltS43_boxOk 8 ⟨5427, 5443, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_60 :
    ltS43_boxOk 8 ⟨5443, 5459, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_61 :
    ltS43_boxOk 8 ⟨5459, 5475, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_62 :
    ltS43_boxOk 8 ⟨5475, 5491, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_63 :
    ltS43_boxOk 8 ⟨5491, 5507, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_64 :
    ltS43_boxOk 8 ⟨5507, 5523, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_65 :
    ltS43_boxOk 8 ⟨5523, 5539, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_66 :
    ltS43_boxOk 8 ⟨5539, 5547, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_67 :
    ltS43_boxOk 8 ⟨5547, 5555, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_68 :
    ltS43_boxOk 8 ⟨5555, 5563, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_69 :
    ltS43_boxOk 8 ⟨5563, 5571, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_70 :
    ltS43_boxOk 8 ⟨5571, 5579, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_71 :
    ltS43_boxOk 8 ⟨5579, 5587, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_72 :
    ltS43_boxOk 8 ⟨5587, 5595, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_73 :
    ltS43_boxOk 8 ⟨5595, 5603, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_74 :
    ltS43_boxOk 8 ⟨5603, 5611, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_75 :
    ltS43_boxOk 8 ⟨5611, 5627, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_76 :
    ltS43_boxOk 8 ⟨5627, 5643, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_77 :
    ltS43_boxOk 8 ⟨5643, 5659, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_78 :
    ltS43_boxOk 8 ⟨5659, 5675, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_79 :
    ltS43_boxOk 8 ⟨5675, 5691, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_80 :
    ltS43_boxOk 8 ⟨5691, 5707, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_81 :
    ltS43_boxOk 8 ⟨5707, 5723, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_82 :
    ltS43_boxOk 8 ⟨5723, 5739, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_83 :
    ltS43_boxOk 8 ⟨5739, 5755, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_84 :
    ltS43_boxOk 8 ⟨5755, 5771, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_85 :
    ltS43_boxOk 8 ⟨5771, 5787, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_86 :
    ltS43_boxOk 8 ⟨5787, 5803, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_87 :
    ltS43_boxOk 8 ⟨5803, 5819, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_88 :
    ltS43_boxOk 8 ⟨5819, 5835, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_89 :
    ltS43_boxOk 8 ⟨5835, 5851, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_90 :
    ltS43_boxOk 8 ⟨5851, 5867, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_91 :
    ltS43_boxOk 8 ⟨5867, 5883, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_92 :
    ltS43_boxOk 8 ⟨5883, 5899, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_93 :
    ltS43_boxOk 8 ⟨5899, 5915, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_94 :
    ltS43_boxOk 8 ⟨5915, 5931, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_95 :
    ltS43_boxOk 8 ⟨5931, 5947, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_96 :
    ltS43_boxOk 8 ⟨5947, 5963, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_97 :
    ltS43_boxOk 8 ⟨5963, 5995, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_98 :
    ltS43_boxOk 8 ⟨5995, 6027, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_99 :
    ltS43_boxOk 8 ⟨6027, 6059, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_100 :
    ltS43_boxOk 8 ⟨6059, 6091, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_101 :
    ltS43_boxOk 8 ⟨6091, 6123, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_102 :
    ltS43_boxOk 8 ⟨6123, 6155, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_103 :
    ltS43_boxOk 8 ⟨6155, 6187, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_104 :
    ltS43_boxOk 8 ⟨6187, 6219, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_105 :
    ltS43_boxOk 8 ⟨6219, 6251, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_106 :
    ltS43_boxOk 8 ⟨6251, 6283, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_107 :
    ltS43_boxOk 8 ⟨6283, 6315, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_108 :
    ltS43_boxOk 8 ⟨6315, 6347, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_109 :
    ltS43_boxOk 8 ⟨6347, 6379, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_110 :
    ltS43_boxOk 8 ⟨6379, 6411, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_111 :
    ltS43_boxOk 8 ⟨6411, 6443, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_112 :
    ltS43_boxOk 8 ⟨6443, 6475, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_113 :
    ltS43_boxOk 8 ⟨6475, 6539, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_114 :
    ltS43_boxOk 8 ⟨6539, 6603, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_115 :
    ltS43_boxOk 8 ⟨6603, 6667, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_116 :
    ltS43_boxOk 8 ⟨6667, 6731, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_117 :
    ltS43_boxOk 8 ⟨6731, 6795, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_118 :
    ltS43_boxOk 8 ⟨6795, 6859, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_119 :
    ltS43_boxOk 8 ⟨6859, 6923, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_120 :
    ltS43_boxOk 8 ⟨6923, 6987, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_121 :
    ltS43_boxOk 8 ⟨6987, 7051, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_122 :
    ltS43_boxOk 8 ⟨7051, 7115, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_123 :
    ltS43_boxOk 8 ⟨7115, 7179, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_124 :
    ltS43_boxOk 8 ⟨7179, 7243, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_125 :
    ltS43_boxOk 8 ⟨7243, 7307, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_126 :
    ltS43_boxOk 8 ⟨7307, 7371, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_127 :
    ltS43_boxOk 8 ⟨7371, 7435, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_128 :
    ltS43_boxOk 8 ⟨7435, 7563, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_129 :
    ltS43_boxOk 8 ⟨7563, 7691, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_130 :
    ltS43_boxOk 8 ⟨7691, 7819, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_131 :
    ltS43_boxOk 8 ⟨7819, 7947, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_132 :
    ltS43_boxOk 8 ⟨7947, 8075, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_133 :
    ltS43_boxOk 8 ⟨8075, 8203, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_134 :
    ltS43_boxOk 8 ⟨8203, 8331, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_135 :
    ltS43_boxOk 8 ⟨8331, 8459, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_136 :
    ltS43_boxOk 8 ⟨8459, 8587, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_137 :
    ltS43_boxOk 8 ⟨8587, 8715, 512, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_138 :
    ltS43_boxOk 8 ⟨8715, 8843, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_139 :
    ltS43_boxOk 8 ⟨8843, 8971, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_140 :
    ltS43_boxOk 8 ⟨8971, 9099, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_141 :
    ltS43_boxOk 8 ⟨9099, 9355, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_142 :
    ltS43_boxOk 8 ⟨9355, 9611, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_143 :
    ltS43_boxOk 8 ⟨9611, 9867, 512, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_144 :
    ltS43_boxOk 8 ⟨9867, 10123, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_145 :
    ltS43_boxOk 8 ⟨10123, 10379, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_146 :
    ltS43_boxOk 8 ⟨10379, 10635, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_147 :
    ltS43_boxOk 8 ⟨10635, 10891, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_148 :
    ltS43_boxOk 8 ⟨10891, 11147, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_149 :
    ltS43_boxOk 8 ⟨11147, 11403, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_150 :
    ltS43_boxOk 8 ⟨11403, 11659, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_151 :
    ltS43_boxOk 8 ⟨11659, 11915, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_152 :
    ltS43_boxOk 8 ⟨11915, 12171, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_153 :
    ltS43_boxOk 8 ⟨12171, 12683, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_154 :
    ltS43_boxOk 8 ⟨12683, 13195, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_155 :
    ltS43_boxOk 8 ⟨13195, 13707, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_156 :
    ltS43_boxOk 8 ⟨13707, 14219, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_157 :
    ltS43_boxOk 8 ⟨14219, 14731, 512, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_158 :
    ltS43_boxOk 8 ⟨14731, 15243, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_159 :
    ltS43_boxOk 8 ⟨15243, 15755, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_160 :
    ltS43_boxOk 8 ⟨15755, 16267, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_161 :
    ltS43_boxOk 8 ⟨16267, 16779, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_162 :
    ltS43_boxOk 8 ⟨16779, 17291, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_163 :
    ltS43_boxOk 8 ⟨17291, 17803, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_164 :
    ltS43_boxOk 8 ⟨17803, 18827, 512, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_165 :
    ltS43_boxOk 8 ⟨18827, 19851, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_166 :
    ltS43_boxOk 8 ⟨19851, 20875, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_167 :
    ltS43_boxOk 8 ⟨20875, 21899, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_168 :
    ltS43_boxOk 8 ⟨21899, 22923, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_169 :
    ltS43_boxOk 8 ⟨22923, 23947, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_170 :
    ltS43_boxOk 8 ⟨23947, 24971, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_171 :
    ltS43_boxOk 8 ⟨24971, 25995, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_172 :
    ltS43_boxOk 8 ⟨25995, 27019, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_173 :
    ltS43_boxOk 8 ⟨27019, 28043, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_174 :
    ltS43_boxOk 8 ⟨28043, 29067, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_175 :
    ltS43_boxOk 8 ⟨29067, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      8 60 1
      5443 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      8 60 1
      9 1 (ltS43_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_59 <|
  hr
private theorem ltS43_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      8 60 1
      6923 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      8 60 1
      5443 512 (ltS43_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_119 <|
  hr
private theorem ltS43_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      8 60 1
      6923 512 ltS43_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp8_175 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS43_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      8 60 1
      9 1 ltS43_sp8_boxes = true :=
  ltS43_sp8_ok_s0 <|
  ltS43_sp8_ok_s1 <|
  ltS43_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
