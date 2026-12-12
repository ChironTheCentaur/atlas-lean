/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS22Core

/-!
# Single Spin Chunk 4 for `[0.5040, 0.5044] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS22` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS22_sp10_0 :
    ltS22_boxOk 10 ⟨2816, 2817, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_1 :
    ltS22_boxOk 10 ⟨2817, 2818, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_2 :
    ltS22_boxOk 10 ⟨5636, 5637, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_3 :
    ltS22_boxOk 10 ⟨5637, 5638, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_4 :
    ltS22_boxOk 10 ⟨5638, 5639, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_5 :
    ltS22_boxOk 10 ⟨5639, 5640, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_6 :
    ltS22_boxOk 10 ⟨5640, 5641, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_7 :
    ltS22_boxOk 10 ⟨5641, 5642, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_8 :
    ltS22_boxOk 10 ⟨5642, 5643, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_9 :
    ltS22_boxOk 10 ⟨5643, 5644, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_10 :
    ltS22_boxOk 10 ⟨5644, 5645, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_11 :
    ltS22_boxOk 10 ⟨5645, 5646, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_12 :
    ltS22_boxOk 10 ⟨5646, 5647, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_13 :
    ltS22_boxOk 10 ⟨5647, 5648, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_14 :
    ltS22_boxOk 10 ⟨5648, 5649, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_15 :
    ltS22_boxOk 10 ⟨5649, 5650, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_16 :
    ltS22_boxOk 10 ⟨5650, 5651, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_17 :
    ltS22_boxOk 10 ⟨5651, 5652, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_18 :
    ltS22_boxOk 10 ⟨5652, 5653, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_19 :
    ltS22_boxOk 10 ⟨5653, 5654, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_20 :
    ltS22_boxOk 10 ⟨5654, 5655, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_21 :
    ltS22_boxOk 10 ⟨5655, 5657, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_22 :
    ltS22_boxOk 10 ⟨5657, 5659, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_23 :
    ltS22_boxOk 10 ⟨5659, 5661, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_24 :
    ltS22_boxOk 10 ⟨5661, 5663, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_25 :
    ltS22_boxOk 10 ⟨5663, 5665, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_26 :
    ltS22_boxOk 10 ⟨5665, 5667, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_27 :
    ltS22_boxOk 10 ⟨5667, 5669, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_28 :
    ltS22_boxOk 10 ⟨5669, 5671, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_29 :
    ltS22_boxOk 10 ⟨5671, 5673, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_30 :
    ltS22_boxOk 10 ⟨5673, 5675, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_31 :
    ltS22_boxOk 10 ⟨5675, 5677, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_32 :
    ltS22_boxOk 10 ⟨5677, 5679, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_33 :
    ltS22_boxOk 10 ⟨5679, 5681, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_34 :
    ltS22_boxOk 10 ⟨5681, 5683, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_35 :
    ltS22_boxOk 10 ⟨5683, 5685, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_36 :
    ltS22_boxOk 10 ⟨5685, 5687, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_37 :
    ltS22_boxOk 10 ⟨5687, 5689, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_38 :
    ltS22_boxOk 10 ⟨5689, 5691, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_39 :
    ltS22_boxOk 10 ⟨5691, 5693, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_40 :
    ltS22_boxOk 10 ⟨5693, 5695, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_41 :
    ltS22_boxOk 10 ⟨5695, 5699, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_42 :
    ltS22_boxOk 10 ⟨5699, 5703, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_43 :
    ltS22_boxOk 10 ⟨5703, 5707, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_44 :
    ltS22_boxOk 10 ⟨5707, 5711, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_45 :
    ltS22_boxOk 10 ⟨5711, 5715, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_46 :
    ltS22_boxOk 10 ⟨5715, 5719, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_47 :
    ltS22_boxOk 10 ⟨5719, 5723, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_48 :
    ltS22_boxOk 10 ⟨5723, 5727, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_49 :
    ltS22_boxOk 10 ⟨5727, 5731, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_50 :
    ltS22_boxOk 10 ⟨5731, 5735, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_51 :
    ltS22_boxOk 10 ⟨5735, 5739, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_52 :
    ltS22_boxOk 10 ⟨5739, 5743, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_53 :
    ltS22_boxOk 10 ⟨5743, 5747, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_54 :
    ltS22_boxOk 10 ⟨5747, 5751, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_55 :
    ltS22_boxOk 10 ⟨5751, 5755, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_56 :
    ltS22_boxOk 10 ⟨5755, 5759, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_57 :
    ltS22_boxOk 10 ⟨5759, 5763, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_58 :
    ltS22_boxOk 10 ⟨5763, 5767, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_59 :
    ltS22_boxOk 10 ⟨5767, 5771, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_60 :
    ltS22_boxOk 10 ⟨5771, 5775, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_61 :
    ltS22_boxOk 10 ⟨5775, 5779, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_62 :
    ltS22_boxOk 10 ⟨5779, 5783, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_63 :
    ltS22_boxOk 10 ⟨5783, 5787, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_64 :
    ltS22_boxOk 10 ⟨5787, 5791, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_65 :
    ltS22_boxOk 10 ⟨5791, 5795, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_66 :
    ltS22_boxOk 10 ⟨5795, 5799, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_67 :
    ltS22_boxOk 10 ⟨5799, 5803, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_68 :
    ltS22_boxOk 10 ⟨5803, 5807, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_69 :
    ltS22_boxOk 10 ⟨5807, 5811, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_70 :
    ltS22_boxOk 10 ⟨5811, 5815, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_71 :
    ltS22_boxOk 10 ⟨5815, 5819, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_72 :
    ltS22_boxOk 10 ⟨5819, 5823, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_73 :
    ltS22_boxOk 10 ⟨5823, 5831, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_74 :
    ltS22_boxOk 10 ⟨5831, 5839, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_75 :
    ltS22_boxOk 10 ⟨5839, 5847, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_76 :
    ltS22_boxOk 10 ⟨5847, 5855, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_77 :
    ltS22_boxOk 10 ⟨5855, 5863, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_78 :
    ltS22_boxOk 10 ⟨5863, 5871, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_79 :
    ltS22_boxOk 10 ⟨5871, 5879, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_80 :
    ltS22_boxOk 10 ⟨5879, 5887, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_81 :
    ltS22_boxOk 10 ⟨5887, 5895, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_82 :
    ltS22_boxOk 10 ⟨5895, 5903, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_83 :
    ltS22_boxOk 10 ⟨5903, 5911, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_84 :
    ltS22_boxOk 10 ⟨5911, 5919, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_85 :
    ltS22_boxOk 10 ⟨5919, 5927, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_86 :
    ltS22_boxOk 10 ⟨5927, 5935, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_87 :
    ltS22_boxOk 10 ⟨5935, 5943, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_88 :
    ltS22_boxOk 10 ⟨5943, 5951, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_89 :
    ltS22_boxOk 10 ⟨5951, 5959, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_90 :
    ltS22_boxOk 10 ⟨5959, 5967, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_91 :
    ltS22_boxOk 10 ⟨5967, 5975, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_92 :
    ltS22_boxOk 10 ⟨5975, 5983, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_93 :
    ltS22_boxOk 10 ⟨5983, 5991, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_94 :
    ltS22_boxOk 10 ⟨5991, 5999, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_95 :
    ltS22_boxOk 10 ⟨5999, 6007, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_96 :
    ltS22_boxOk 10 ⟨6007, 6015, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_97 :
    ltS22_boxOk 10 ⟨6015, 6023, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_98 :
    ltS22_boxOk 10 ⟨6023, 6031, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_99 :
    ltS22_boxOk 10 ⟨6031, 6039, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_100 :
    ltS22_boxOk 10 ⟨6039, 6047, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_101 :
    ltS22_boxOk 10 ⟨6047, 6055, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_102 :
    ltS22_boxOk 10 ⟨6055, 6063, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_103 :
    ltS22_boxOk 10 ⟨6063, 6071, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_104 :
    ltS22_boxOk 10 ⟨6071, 6079, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_105 :
    ltS22_boxOk 10 ⟨6079, 6087, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_106 :
    ltS22_boxOk 10 ⟨6087, 6095, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_107 :
    ltS22_boxOk 10 ⟨6095, 6103, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_108 :
    ltS22_boxOk 10 ⟨6103, 6111, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_109 :
    ltS22_boxOk 10 ⟨6111, 6119, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_110 :
    ltS22_boxOk 10 ⟨6119, 6127, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_111 :
    ltS22_boxOk 10 ⟨6127, 6135, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_112 :
    ltS22_boxOk 10 ⟨6135, 6143, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_113 :
    ltS22_boxOk 10 ⟨6143, 6151, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_114 :
    ltS22_boxOk 10 ⟨6151, 6159, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_115 :
    ltS22_boxOk 10 ⟨6159, 6167, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_116 :
    ltS22_boxOk 10 ⟨6167, 6175, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_117 :
    ltS22_boxOk 10 ⟨6175, 6183, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_118 :
    ltS22_boxOk 10 ⟨6183, 6191, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_119 :
    ltS22_boxOk 10 ⟨6191, 6199, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_120 :
    ltS22_boxOk 10 ⟨6199, 6207, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_121 :
    ltS22_boxOk 10 ⟨6207, 6215, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_122 :
    ltS22_boxOk 10 ⟨6215, 6223, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_123 :
    ltS22_boxOk 10 ⟨6223, 6231, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_124 :
    ltS22_boxOk 10 ⟨6231, 6239, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_125 :
    ltS22_boxOk 10 ⟨6239, 6247, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_126 :
    ltS22_boxOk 10 ⟨6247, 6255, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_127 :
    ltS22_boxOk 10 ⟨6255, 6263, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_128 :
    ltS22_boxOk 10 ⟨6263, 6271, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_129 :
    ltS22_boxOk 10 ⟨6271, 6279, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_130 :
    ltS22_boxOk 10 ⟨6279, 6287, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_131 :
    ltS22_boxOk 10 ⟨6287, 6295, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_132 :
    ltS22_boxOk 10 ⟨6295, 6303, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_133 :
    ltS22_boxOk 10 ⟨6303, 6311, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_134 :
    ltS22_boxOk 10 ⟨6311, 6319, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_135 :
    ltS22_boxOk 10 ⟨6319, 6327, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_136 :
    ltS22_boxOk 10 ⟨6327, 6335, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_137 :
    ltS22_boxOk 10 ⟨6335, 6343, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_138 :
    ltS22_boxOk 10 ⟨6343, 6351, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_139 :
    ltS22_boxOk 10 ⟨6351, 6359, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_140 :
    ltS22_boxOk 10 ⟨6359, 6367, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_141 :
    ltS22_boxOk 10 ⟨6367, 6375, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_142 :
    ltS22_boxOk 10 ⟨6375, 6383, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_143 :
    ltS22_boxOk 10 ⟨6383, 6391, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_144 :
    ltS22_boxOk 10 ⟨6391, 6399, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_145 :
    ltS22_boxOk 10 ⟨6399, 6407, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_146 :
    ltS22_boxOk 10 ⟨6407, 6415, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_147 :
    ltS22_boxOk 10 ⟨6415, 6423, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_148 :
    ltS22_boxOk 10 ⟨6423, 6431, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_149 :
    ltS22_boxOk 10 ⟨6431, 6439, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_150 :
    ltS22_boxOk 10 ⟨6439, 6447, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_151 :
    ltS22_boxOk 10 ⟨6447, 6455, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_152 :
    ltS22_boxOk 10 ⟨6455, 6463, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_153 :
    ltS22_boxOk 10 ⟨6463, 6471, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_154 :
    ltS22_boxOk 10 ⟨6471, 6479, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_155 :
    ltS22_boxOk 10 ⟨6479, 6495, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_156 :
    ltS22_boxOk 10 ⟨6495, 6511, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_157 :
    ltS22_boxOk 10 ⟨6511, 6527, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_158 :
    ltS22_boxOk 10 ⟨6527, 6543, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_159 :
    ltS22_boxOk 10 ⟨6543, 6559, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_160 :
    ltS22_boxOk 10 ⟨6559, 6575, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_161 :
    ltS22_boxOk 10 ⟨6575, 6591, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_162 :
    ltS22_boxOk 10 ⟨6591, 6607, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_163 :
    ltS22_boxOk 10 ⟨6607, 6623, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_164 :
    ltS22_boxOk 10 ⟨6623, 6639, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_165 :
    ltS22_boxOk 10 ⟨6639, 6655, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_166 :
    ltS22_boxOk 10 ⟨6655, 6671, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_167 :
    ltS22_boxOk 10 ⟨6671, 6687, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_168 :
    ltS22_boxOk 10 ⟨6687, 6703, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_169 :
    ltS22_boxOk 10 ⟨6703, 6719, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_170 :
    ltS22_boxOk 10 ⟨6719, 6735, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_171 :
    ltS22_boxOk 10 ⟨6735, 6751, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_172 :
    ltS22_boxOk 10 ⟨6751, 6767, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_173 :
    ltS22_boxOk 10 ⟨6767, 6783, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_174 :
    ltS22_boxOk 10 ⟨6783, 6799, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_175 :
    ltS22_boxOk 10 ⟨6799, 6815, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_176 :
    ltS22_boxOk 10 ⟨6815, 6831, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_177 :
    ltS22_boxOk 10 ⟨6831, 6847, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_178 :
    ltS22_boxOk 10 ⟨6847, 6863, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_179 :
    ltS22_boxOk 10 ⟨6863, 6879, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_180 :
    ltS22_boxOk 10 ⟨6879, 6895, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_181 :
    ltS22_boxOk 10 ⟨6895, 6911, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_182 :
    ltS22_boxOk 10 ⟨6911, 6927, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_183 :
    ltS22_boxOk 10 ⟨6927, 6943, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_184 :
    ltS22_boxOk 10 ⟨6943, 6959, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_185 :
    ltS22_boxOk 10 ⟨6959, 6975, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_186 :
    ltS22_boxOk 10 ⟨6975, 6991, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_187 :
    ltS22_boxOk 10 ⟨6991, 7007, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_188 :
    ltS22_boxOk 10 ⟨7007, 7023, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_189 :
    ltS22_boxOk 10 ⟨7023, 7039, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_190 :
    ltS22_boxOk 10 ⟨7039, 7055, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_191 :
    ltS22_boxOk 10 ⟨7055, 7071, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_192 :
    ltS22_boxOk 10 ⟨7071, 7087, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_193 :
    ltS22_boxOk 10 ⟨7087, 7103, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_194 :
    ltS22_boxOk 10 ⟨7103, 7135, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_195 :
    ltS22_boxOk 10 ⟨7135, 7167, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_196 :
    ltS22_boxOk 10 ⟨7167, 7199, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_197 :
    ltS22_boxOk 10 ⟨7199, 7231, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_198 :
    ltS22_boxOk 10 ⟨7231, 7263, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_199 :
    ltS22_boxOk 10 ⟨7263, 7295, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_200 :
    ltS22_boxOk 10 ⟨7295, 7327, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_201 :
    ltS22_boxOk 10 ⟨7327, 7359, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_202 :
    ltS22_boxOk 10 ⟨7359, 7391, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_203 :
    ltS22_boxOk 10 ⟨7391, 7423, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_204 :
    ltS22_boxOk 10 ⟨7423, 7455, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_205 :
    ltS22_boxOk 10 ⟨7455, 7487, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_206 :
    ltS22_boxOk 10 ⟨7487, 7519, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_207 :
    ltS22_boxOk 10 ⟨7519, 7551, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_208 :
    ltS22_boxOk 10 ⟨7551, 7583, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_209 :
    ltS22_boxOk 10 ⟨7583, 7615, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_210 :
    ltS22_boxOk 10 ⟨7615, 7647, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_211 :
    ltS22_boxOk 10 ⟨7647, 7679, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_212 :
    ltS22_boxOk 10 ⟨7679, 7711, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_213 :
    ltS22_boxOk 10 ⟨7711, 7743, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_214 :
    ltS22_boxOk 10 ⟨7743, 7775, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_215 :
    ltS22_boxOk 10 ⟨7775, 7807, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_216 :
    ltS22_boxOk 10 ⟨7807, 7839, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_217 :
    ltS22_boxOk 10 ⟨7839, 7871, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_218 :
    ltS22_boxOk 10 ⟨7871, 7903, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_219 :
    ltS22_boxOk 10 ⟨7903, 7935, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_220 :
    ltS22_boxOk 10 ⟨7935, 7967, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_221 :
    ltS22_boxOk 10 ⟨7967, 7999, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_222 :
    ltS22_boxOk 10 ⟨7999, 8031, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_223 :
    ltS22_boxOk 10 ⟨8031, 8063, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_224 :
    ltS22_boxOk 10 ⟨8063, 8095, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_225 :
    ltS22_boxOk 10 ⟨8095, 8127, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_226 :
    ltS22_boxOk 10 ⟨8127, 8159, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_227 :
    ltS22_boxOk 10 ⟨8159, 8223, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_228 :
    ltS22_boxOk 10 ⟨8223, 8287, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_229 :
    ltS22_boxOk 10 ⟨8287, 8351, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_230 :
    ltS22_boxOk 10 ⟨8351, 8415, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_231 :
    ltS22_boxOk 10 ⟨8415, 8479, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_232 :
    ltS22_boxOk 10 ⟨8479, 8543, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_233 :
    ltS22_boxOk 10 ⟨8543, 8607, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_234 :
    ltS22_boxOk 10 ⟨8607, 8671, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_235 :
    ltS22_boxOk 10 ⟨8671, 8735, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_236 :
    ltS22_boxOk 10 ⟨8735, 8799, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_237 :
    ltS22_boxOk 10 ⟨8799, 8863, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_238 :
    ltS22_boxOk 10 ⟨8863, 8927, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_239 :
    ltS22_boxOk 10 ⟨8927, 8991, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_240 :
    ltS22_boxOk 10 ⟨8991, 9055, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_241 :
    ltS22_boxOk 10 ⟨9055, 9119, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_242 :
    ltS22_boxOk 10 ⟨9119, 9183, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_243 :
    ltS22_boxOk 10 ⟨9183, 9247, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_244 :
    ltS22_boxOk 10 ⟨9247, 9311, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_245 :
    ltS22_boxOk 10 ⟨9311, 9375, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_246 :
    ltS22_boxOk 10 ⟨9375, 9439, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_247 :
    ltS22_boxOk 10 ⟨9439, 9503, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_248 :
    ltS22_boxOk 10 ⟨9503, 9567, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_249 :
    ltS22_boxOk 10 ⟨9567, 9631, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_250 :
    ltS22_boxOk 10 ⟨9631, 9695, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_251 :
    ltS22_boxOk 10 ⟨9695, 9759, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_252 :
    ltS22_boxOk 10 ⟨9759, 9823, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_253 :
    ltS22_boxOk 10 ⟨9823, 9887, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_254 :
    ltS22_boxOk 10 ⟨9887, 9951, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_255 :
    ltS22_boxOk 10 ⟨9951, 10079, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_256 :
    ltS22_boxOk 10 ⟨10079, 10207, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_257 :
    ltS22_boxOk 10 ⟨10207, 10335, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_258 :
    ltS22_boxOk 10 ⟨10335, 10463, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_259 :
    ltS22_boxOk 10 ⟨10463, 10591, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_260 :
    ltS22_boxOk 10 ⟨10591, 10719, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_261 :
    ltS22_boxOk 10 ⟨10719, 10847, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_262 :
    ltS22_boxOk 10 ⟨10847, 10975, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_263 :
    ltS22_boxOk 10 ⟨10975, 11103, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_264 :
    ltS22_boxOk 10 ⟨11103, 11231, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_265 :
    ltS22_boxOk 10 ⟨11231, 11359, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_266 :
    ltS22_boxOk 10 ⟨11359, 11487, 512, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_267 :
    ltS22_boxOk 10 ⟨11487, 11615, 512, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_268 :
    ltS22_boxOk 10 ⟨11615, 11743, 512, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_269 :
    ltS22_boxOk 10 ⟨11743, 11871, 512, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_270 :
    ltS22_boxOk 10 ⟨11871, 11999, 512, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_271 :
    ltS22_boxOk 10 ⟨11999, 12127, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_272 :
    ltS22_boxOk 10 ⟨12127, 12255, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_273 :
    ltS22_boxOk 10 ⟨12255, 12383, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_274 :
    ltS22_boxOk 10 ⟨12383, 12511, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_275 :
    ltS22_boxOk 10 ⟨12511, 12639, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_276 :
    ltS22_boxOk 10 ⟨12639, 12767, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_277 :
    ltS22_boxOk 10 ⟨12767, 12895, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_278 :
    ltS22_boxOk 10 ⟨12895, 13151, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_279 :
    ltS22_boxOk 10 ⟨13151, 13407, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_280 :
    ltS22_boxOk 10 ⟨13407, 13663, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_281 :
    ltS22_boxOk 10 ⟨13663, 13919, 512, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_282 :
    ltS22_boxOk 10 ⟨13919, 14175, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_283 :
    ltS22_boxOk 10 ⟨14175, 14431, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_284 :
    ltS22_boxOk 10 ⟨14431, 14687, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_285 :
    ltS22_boxOk 10 ⟨14687, 14943, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_286 :
    ltS22_boxOk 10 ⟨14943, 15199, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_287 :
    ltS22_boxOk 10 ⟨15199, 15455, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_288 :
    ltS22_boxOk 10 ⟨15455, 15711, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_289 :
    ltS22_boxOk 10 ⟨15711, 15967, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_290 :
    ltS22_boxOk 10 ⟨15967, 16223, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_291 :
    ltS22_boxOk 10 ⟨16223, 16479, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_292 :
    ltS22_boxOk 10 ⟨16479, 16735, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_293 :
    ltS22_boxOk 10 ⟨16735, 16991, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_294 :
    ltS22_boxOk 10 ⟨16991, 17247, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_295 :
    ltS22_boxOk 10 ⟨17247, 17503, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_296 :
    ltS22_boxOk 10 ⟨17503, 17759, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_297 :
    ltS22_boxOk 10 ⟨17759, 18015, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_298 :
    ltS22_boxOk 10 ⟨18015, 18271, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_299 :
    ltS22_boxOk 10 ⟨18271, 18783, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_300 :
    ltS22_boxOk 10 ⟨18783, 19295, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_301 :
    ltS22_boxOk 10 ⟨19295, 19807, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_302 :
    ltS22_boxOk 10 ⟨19807, 20319, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_303 :
    ltS22_boxOk 10 ⟨20319, 20831, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_304 :
    ltS22_boxOk 10 ⟨20831, 21343, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_305 :
    ltS22_boxOk 10 ⟨21343, 21855, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_306 :
    ltS22_boxOk 10 ⟨21855, 22367, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_307 :
    ltS22_boxOk 10 ⟨22367, 22879, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_308 :
    ltS22_boxOk 10 ⟨22879, 23391, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_309 :
    ltS22_boxOk 10 ⟨23391, 23903, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_310 :
    ltS22_boxOk 10 ⟨23903, 24415, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_311 :
    ltS22_boxOk 10 ⟨24415, 24927, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_312 :
    ltS22_boxOk 10 ⟨24927, 25439, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_313 :
    ltS22_boxOk 10 ⟨25439, 25951, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_314 :
    ltS22_boxOk 10 ⟨25951, 26463, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_315 :
    ltS22_boxOk 10 ⟨26463, 26975, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_316 :
    ltS22_boxOk 10 ⟨26975, 27487, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_317 :
    ltS22_boxOk 10 ⟨27487, 27999, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_318 :
    ltS22_boxOk 10 ⟨27999, 28511, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_319 :
    ltS22_boxOk 10 ⟨28511, 29535, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_320 :
    ltS22_boxOk 10 ⟨59070, 60255, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_321 :
    ltS22_boxOk 10 ⟨60255, 61440, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      5771 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      11 1 (ltS22_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_59 <|
  hr
private theorem ltS22_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      6199 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      5771 512 (ltS22_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_119 <|
  hr
private theorem ltS22_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      6879 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      6199 512 (ltS22_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_179 <|
  hr
private theorem ltS22_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      8991 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      6879 512 (ltS22_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_239 <|
  hr
private theorem ltS22_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      18783 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      8991 512 (ltS22_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_299 <|
  hr
private theorem ltS22_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      18783 512 ltS22_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp10_321 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS22_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      10 60 1
      11 1 ltS22_sp10_boxes = true :=
  ltS22_sp10_ok_s0 <|
  ltS22_sp10_ok_s1 <|
  ltS22_sp10_ok_s2 <|
  ltS22_sp10_ok_s3 <|
  ltS22_sp10_ok_s4 <|
  ltS22_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
