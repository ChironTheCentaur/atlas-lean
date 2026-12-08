/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0Core

/-!
# Single Spin Chunk 3 for `[0.5015, 0.5016875] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS1baa0` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa0_sp8_0 :
    ltS1baa0_boxOk 8 ⟨4608, 4609, 512, 31, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_1 :
    ltS1baa0_boxOk 8 ⟨4609, 4611, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_2 :
    ltS1baa0_boxOk 8 ⟨4611, 4615, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_3 :
    ltS1baa0_boxOk 8 ⟨4615, 4619, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_4 :
    ltS1baa0_boxOk 8 ⟨4619, 4623, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_5 :
    ltS1baa0_boxOk 8 ⟨4623, 4631, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_6 :
    ltS1baa0_boxOk 8 ⟨4631, 4639, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_7 :
    ltS1baa0_boxOk 8 ⟨4639, 4647, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_8 :
    ltS1baa0_boxOk 8 ⟨4647, 4655, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_9 :
    ltS1baa0_boxOk 8 ⟨4655, 4663, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_10 :
    ltS1baa0_boxOk 8 ⟨4663, 4671, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_11 :
    ltS1baa0_boxOk 8 ⟨4671, 4679, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_12 :
    ltS1baa0_boxOk 8 ⟨4679, 4687, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_13 :
    ltS1baa0_boxOk 8 ⟨4687, 4695, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_14 :
    ltS1baa0_boxOk 8 ⟨4695, 4703, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_15 :
    ltS1baa0_boxOk 8 ⟨4703, 4711, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_16 :
    ltS1baa0_boxOk 8 ⟨4711, 4727, 512, 31, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_17 :
    ltS1baa0_boxOk 8 ⟨4727, 4743, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_18 :
    ltS1baa0_boxOk 8 ⟨4743, 4759, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_19 :
    ltS1baa0_boxOk 8 ⟨4759, 4775, 512, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_20 :
    ltS1baa0_boxOk 8 ⟨4775, 4791, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_21 :
    ltS1baa0_boxOk 8 ⟨4791, 4807, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_22 :
    ltS1baa0_boxOk 8 ⟨4807, 4823, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_23 :
    ltS1baa0_boxOk 8 ⟨4823, 4839, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_24 :
    ltS1baa0_boxOk 8 ⟨4839, 4855, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_25 :
    ltS1baa0_boxOk 8 ⟨4855, 4871, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_26 :
    ltS1baa0_boxOk 8 ⟨4871, 4887, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_27 :
    ltS1baa0_boxOk 8 ⟨4887, 4903, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_28 :
    ltS1baa0_boxOk 8 ⟨4903, 4919, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_29 :
    ltS1baa0_boxOk 8 ⟨4919, 4935, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_30 :
    ltS1baa0_boxOk 8 ⟨4935, 4951, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_31 :
    ltS1baa0_boxOk 8 ⟨4951, 4967, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_32 :
    ltS1baa0_boxOk 8 ⟨4967, 4983, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_33 :
    ltS1baa0_boxOk 8 ⟨4983, 4999, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_34 :
    ltS1baa0_boxOk 8 ⟨4999, 5015, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_35 :
    ltS1baa0_boxOk 8 ⟨5015, 5031, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_36 :
    ltS1baa0_boxOk 8 ⟨5031, 5047, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_37 :
    ltS1baa0_boxOk 8 ⟨5047, 5063, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_38 :
    ltS1baa0_boxOk 8 ⟨5063, 5079, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_39 :
    ltS1baa0_boxOk 8 ⟨5079, 5095, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_40 :
    ltS1baa0_boxOk 8 ⟨5095, 5111, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_41 :
    ltS1baa0_boxOk 8 ⟨5111, 5127, 512, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_42 :
    ltS1baa0_boxOk 8 ⟨5127, 5143, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_43 :
    ltS1baa0_boxOk 8 ⟨5143, 5159, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_44 :
    ltS1baa0_boxOk 8 ⟨5159, 5175, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_45 :
    ltS1baa0_boxOk 8 ⟨5175, 5191, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_46 :
    ltS1baa0_boxOk 8 ⟨5191, 5207, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_47 :
    ltS1baa0_boxOk 8 ⟨5207, 5223, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_48 :
    ltS1baa0_boxOk 8 ⟨5223, 5239, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_49 :
    ltS1baa0_boxOk 8 ⟨5239, 5255, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_50 :
    ltS1baa0_boxOk 8 ⟨5255, 5271, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_51 :
    ltS1baa0_boxOk 8 ⟨5271, 5287, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_52 :
    ltS1baa0_boxOk 8 ⟨5287, 5303, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_53 :
    ltS1baa0_boxOk 8 ⟨5303, 5319, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_54 :
    ltS1baa0_boxOk 8 ⟨5319, 5335, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_55 :
    ltS1baa0_boxOk 8 ⟨5335, 5351, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_56 :
    ltS1baa0_boxOk 8 ⟨5351, 5367, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_57 :
    ltS1baa0_boxOk 8 ⟨5367, 5383, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_58 :
    ltS1baa0_boxOk 8 ⟨5383, 5399, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_59 :
    ltS1baa0_boxOk 8 ⟨5399, 5415, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_60 :
    ltS1baa0_boxOk 8 ⟨5415, 5431, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_61 :
    ltS1baa0_boxOk 8 ⟨5431, 5447, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_62 :
    ltS1baa0_boxOk 8 ⟨5447, 5463, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_63 :
    ltS1baa0_boxOk 8 ⟨5463, 5479, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_64 :
    ltS1baa0_boxOk 8 ⟨5479, 5495, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_65 :
    ltS1baa0_boxOk 8 ⟨5495, 5511, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_66 :
    ltS1baa0_boxOk 8 ⟨5511, 5527, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_67 :
    ltS1baa0_boxOk 8 ⟨5527, 5543, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_68 :
    ltS1baa0_boxOk 8 ⟨5543, 5559, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_69 :
    ltS1baa0_boxOk 8 ⟨5559, 5575, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_70 :
    ltS1baa0_boxOk 8 ⟨5575, 5591, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_71 :
    ltS1baa0_boxOk 8 ⟨5591, 5607, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_72 :
    ltS1baa0_boxOk 8 ⟨5607, 5623, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_73 :
    ltS1baa0_boxOk 8 ⟨5623, 5639, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_74 :
    ltS1baa0_boxOk 8 ⟨5639, 5655, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_75 :
    ltS1baa0_boxOk 8 ⟨5655, 5671, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_76 :
    ltS1baa0_boxOk 8 ⟨5671, 5687, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_77 :
    ltS1baa0_boxOk 8 ⟨5687, 5703, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_78 :
    ltS1baa0_boxOk 8 ⟨5703, 5719, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_79 :
    ltS1baa0_boxOk 8 ⟨5719, 5735, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_80 :
    ltS1baa0_boxOk 8 ⟨5735, 5751, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_81 :
    ltS1baa0_boxOk 8 ⟨5751, 5767, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_82 :
    ltS1baa0_boxOk 8 ⟨5767, 5783, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_83 :
    ltS1baa0_boxOk 8 ⟨5783, 5799, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_84 :
    ltS1baa0_boxOk 8 ⟨5799, 5815, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_85 :
    ltS1baa0_boxOk 8 ⟨5815, 5831, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_86 :
    ltS1baa0_boxOk 8 ⟨5831, 5847, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_87 :
    ltS1baa0_boxOk 8 ⟨5847, 5863, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_88 :
    ltS1baa0_boxOk 8 ⟨5863, 5879, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_89 :
    ltS1baa0_boxOk 8 ⟨5879, 5895, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_90 :
    ltS1baa0_boxOk 8 ⟨5895, 5911, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_91 :
    ltS1baa0_boxOk 8 ⟨5911, 5943, 512, 30, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_92 :
    ltS1baa0_boxOk 8 ⟨5943, 5975, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_93 :
    ltS1baa0_boxOk 8 ⟨5975, 6007, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_94 :
    ltS1baa0_boxOk 8 ⟨6007, 6039, 512, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_95 :
    ltS1baa0_boxOk 8 ⟨6039, 6071, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_96 :
    ltS1baa0_boxOk 8 ⟨6071, 6103, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_97 :
    ltS1baa0_boxOk 8 ⟨6103, 6135, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_98 :
    ltS1baa0_boxOk 8 ⟨6135, 6167, 512, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_99 :
    ltS1baa0_boxOk 8 ⟨6167, 6199, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_100 :
    ltS1baa0_boxOk 8 ⟨6199, 6231, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_101 :
    ltS1baa0_boxOk 8 ⟨6231, 6263, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_102 :
    ltS1baa0_boxOk 8 ⟨6263, 6295, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_103 :
    ltS1baa0_boxOk 8 ⟨6295, 6327, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_104 :
    ltS1baa0_boxOk 8 ⟨6327, 6359, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_105 :
    ltS1baa0_boxOk 8 ⟨6359, 6391, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_106 :
    ltS1baa0_boxOk 8 ⟨6391, 6423, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_107 :
    ltS1baa0_boxOk 8 ⟨6423, 6487, 512, 29, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_108 :
    ltS1baa0_boxOk 8 ⟨6487, 6551, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_109 :
    ltS1baa0_boxOk 8 ⟨6551, 6615, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_110 :
    ltS1baa0_boxOk 8 ⟨6615, 6679, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_111 :
    ltS1baa0_boxOk 8 ⟨6679, 6743, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_112 :
    ltS1baa0_boxOk 8 ⟨6743, 6807, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_113 :
    ltS1baa0_boxOk 8 ⟨6807, 6871, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_114 :
    ltS1baa0_boxOk 8 ⟨6871, 6935, 512, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_115 :
    ltS1baa0_boxOk 8 ⟨6935, 6999, 512, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_116 :
    ltS1baa0_boxOk 8 ⟨6999, 7063, 512, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_117 :
    ltS1baa0_boxOk 8 ⟨7063, 7127, 512, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_118 :
    ltS1baa0_boxOk 8 ⟨7127, 7191, 512, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_119 :
    ltS1baa0_boxOk 8 ⟨7191, 7255, 512, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_120 :
    ltS1baa0_boxOk 8 ⟨7255, 7319, 512, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_121 :
    ltS1baa0_boxOk 8 ⟨7319, 7383, 512, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_122 :
    ltS1baa0_boxOk 8 ⟨7383, 7511, 512, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_123 :
    ltS1baa0_boxOk 8 ⟨7511, 7639, 512, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_124 :
    ltS1baa0_boxOk 8 ⟨7639, 7767, 512, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_125 :
    ltS1baa0_boxOk 8 ⟨7767, 7895, 512, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_126 :
    ltS1baa0_boxOk 8 ⟨7895, 8023, 512, 28, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_127 :
    ltS1baa0_boxOk 8 ⟨8023, 8151, 512, 28, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_128 :
    ltS1baa0_boxOk 8 ⟨8151, 8279, 512, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_129 :
    ltS1baa0_boxOk 8 ⟨8279, 8407, 512, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_130 :
    ltS1baa0_boxOk 8 ⟨8407, 8535, 512, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_131 :
    ltS1baa0_boxOk 8 ⟨8535, 8663, 512, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_132 :
    ltS1baa0_boxOk 8 ⟨8663, 8791, 512, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_133 :
    ltS1baa0_boxOk 8 ⟨8791, 8919, 512, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_134 :
    ltS1baa0_boxOk 8 ⟨8919, 9047, 512, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_135 :
    ltS1baa0_boxOk 8 ⟨9047, 9303, 512, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_136 :
    ltS1baa0_boxOk 8 ⟨9303, 9559, 512, 26, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_137 :
    ltS1baa0_boxOk 8 ⟨9559, 9815, 512, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_138 :
    ltS1baa0_boxOk 8 ⟨9815, 10071, 512, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_139 :
    ltS1baa0_boxOk 8 ⟨10071, 10327, 512, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_140 :
    ltS1baa0_boxOk 8 ⟨10327, 10583, 512, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_141 :
    ltS1baa0_boxOk 8 ⟨10583, 10839, 512, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_142 :
    ltS1baa0_boxOk 8 ⟨10839, 11095, 512, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_143 :
    ltS1baa0_boxOk 8 ⟨11095, 11351, 512, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_144 :
    ltS1baa0_boxOk 8 ⟨11351, 11607, 512, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_145 :
    ltS1baa0_boxOk 8 ⟨11607, 11863, 512, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_146 :
    ltS1baa0_boxOk 8 ⟨11863, 12119, 512, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_147 :
    ltS1baa0_boxOk 8 ⟨12119, 12631, 512, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_148 :
    ltS1baa0_boxOk 8 ⟨12631, 13143, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_149 :
    ltS1baa0_boxOk 8 ⟨13143, 13655, 512, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_150 :
    ltS1baa0_boxOk 8 ⟨13655, 14167, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_151 :
    ltS1baa0_boxOk 8 ⟨14167, 14679, 512, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_152 :
    ltS1baa0_boxOk 8 ⟨14679, 15191, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_153 :
    ltS1baa0_boxOk 8 ⟨15191, 15703, 512, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_154 :
    ltS1baa0_boxOk 8 ⟨15703, 16215, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_155 :
    ltS1baa0_boxOk 8 ⟨16215, 16727, 512, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_156 :
    ltS1baa0_boxOk 8 ⟨16727, 17239, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_157 :
    ltS1baa0_boxOk 8 ⟨17239, 17751, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_158 :
    ltS1baa0_boxOk 8 ⟨17751, 18775, 512, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_159 :
    ltS1baa0_boxOk 8 ⟨18775, 19799, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_160 :
    ltS1baa0_boxOk 8 ⟨19799, 20823, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_161 :
    ltS1baa0_boxOk 8 ⟨20823, 21847, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_162 :
    ltS1baa0_boxOk 8 ⟨21847, 22871, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_163 :
    ltS1baa0_boxOk 8 ⟨22871, 23895, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_164 :
    ltS1baa0_boxOk 8 ⟨23895, 24919, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_165 :
    ltS1baa0_boxOk 8 ⟨24919, 25943, 512, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_166 :
    ltS1baa0_boxOk 8 ⟨25943, 26967, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_167 :
    ltS1baa0_boxOk 8 ⟨26967, 27991, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_168 :
    ltS1baa0_boxOk 8 ⟨27991, 29015, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_169 :
    ltS1baa0_boxOk 8 ⟨29015, 31063, 512, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_170 :
    ltS1baa0_boxOk 8 ⟨31063, 33111, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_171 :
    ltS1baa0_boxOk 8 ⟨66222, 68951, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_172 :
    ltS1baa0_boxOk 8 ⟨68951, 71680, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa0_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      8 70 1
      5415 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      8 70 1
      9 1 (ltS1baa0_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_59 <|
  hr
private theorem ltS1baa0_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      8 70 1
      7255 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      8 70 1
      5415 512 (ltS1baa0_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_119 <|
  hr
private theorem ltS1baa0_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      8 70 1
      7255 512 ltS1baa0_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa0_sp8_172 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1baa0_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa0_m11 ltS1baa0_m11Col ltS1baa0_hsI
      8 70 1
      9 1 ltS1baa0_sp8_boxes = true :=
  ltS1baa0_sp8_ok_s0 <|
  ltS1baa0_sp8_ok_s1 <|
  ltS1baa0_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
