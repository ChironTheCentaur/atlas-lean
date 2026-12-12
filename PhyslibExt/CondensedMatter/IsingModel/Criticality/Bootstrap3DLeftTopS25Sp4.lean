/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Core

/-!
# Single Spin Chunk 4 for `[0.5051, 0.505325] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS25` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS25_sp10_0 :
    ltS25_boxOk 10 ⟨5632, 5633, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_1 :
    ltS25_boxOk 10 ⟨5633, 5634, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_2 :
    ltS25_boxOk 10 ⟨5634, 5635, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_3 :
    ltS25_boxOk 10 ⟨5635, 5636, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_4 :
    ltS25_boxOk 10 ⟨5636, 5637, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_5 :
    ltS25_boxOk 10 ⟨5637, 5638, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_6 :
    ltS25_boxOk 10 ⟨5638, 5639, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_7 :
    ltS25_boxOk 10 ⟨5639, 5640, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_8 :
    ltS25_boxOk 10 ⟨5640, 5641, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_9 :
    ltS25_boxOk 10 ⟨5641, 5642, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_10 :
    ltS25_boxOk 10 ⟨5642, 5643, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_11 :
    ltS25_boxOk 10 ⟨5643, 5644, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_12 :
    ltS25_boxOk 10 ⟨5644, 5645, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_13 :
    ltS25_boxOk 10 ⟨5645, 5646, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_14 :
    ltS25_boxOk 10 ⟨5646, 5647, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_15 :
    ltS25_boxOk 10 ⟨5647, 5648, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_16 :
    ltS25_boxOk 10 ⟨5648, 5649, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_17 :
    ltS25_boxOk 10 ⟨5649, 5650, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_18 :
    ltS25_boxOk 10 ⟨5650, 5651, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_19 :
    ltS25_boxOk 10 ⟨5651, 5652, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_20 :
    ltS25_boxOk 10 ⟨5652, 5653, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_21 :
    ltS25_boxOk 10 ⟨5653, 5654, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_22 :
    ltS25_boxOk 10 ⟨5654, 5655, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_23 :
    ltS25_boxOk 10 ⟨5655, 5656, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_24 :
    ltS25_boxOk 10 ⟨5656, 5657, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_25 :
    ltS25_boxOk 10 ⟨5657, 5658, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_26 :
    ltS25_boxOk 10 ⟨5658, 5659, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_27 :
    ltS25_boxOk 10 ⟨5659, 5660, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_28 :
    ltS25_boxOk 10 ⟨5660, 5661, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_29 :
    ltS25_boxOk 10 ⟨5661, 5663, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_30 :
    ltS25_boxOk 10 ⟨5663, 5665, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_31 :
    ltS25_boxOk 10 ⟨5665, 5667, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_32 :
    ltS25_boxOk 10 ⟨5667, 5669, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_33 :
    ltS25_boxOk 10 ⟨5669, 5671, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_34 :
    ltS25_boxOk 10 ⟨5671, 5673, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_35 :
    ltS25_boxOk 10 ⟨5673, 5675, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_36 :
    ltS25_boxOk 10 ⟨5675, 5677, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_37 :
    ltS25_boxOk 10 ⟨5677, 5679, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_38 :
    ltS25_boxOk 10 ⟨5679, 5681, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_39 :
    ltS25_boxOk 10 ⟨5681, 5683, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_40 :
    ltS25_boxOk 10 ⟨5683, 5685, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_41 :
    ltS25_boxOk 10 ⟨5685, 5687, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_42 :
    ltS25_boxOk 10 ⟨5687, 5689, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_43 :
    ltS25_boxOk 10 ⟨5689, 5691, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_44 :
    ltS25_boxOk 10 ⟨5691, 5693, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_45 :
    ltS25_boxOk 10 ⟨5693, 5695, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_46 :
    ltS25_boxOk 10 ⟨5695, 5697, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_47 :
    ltS25_boxOk 10 ⟨5697, 5701, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_48 :
    ltS25_boxOk 10 ⟨5701, 5705, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_49 :
    ltS25_boxOk 10 ⟨5705, 5709, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_50 :
    ltS25_boxOk 10 ⟨5709, 5713, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_51 :
    ltS25_boxOk 10 ⟨5713, 5717, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_52 :
    ltS25_boxOk 10 ⟨5717, 5721, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_53 :
    ltS25_boxOk 10 ⟨5721, 5725, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_54 :
    ltS25_boxOk 10 ⟨5725, 5729, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_55 :
    ltS25_boxOk 10 ⟨5729, 5733, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_56 :
    ltS25_boxOk 10 ⟨5733, 5737, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_57 :
    ltS25_boxOk 10 ⟨5737, 5741, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_58 :
    ltS25_boxOk 10 ⟨5741, 5745, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_59 :
    ltS25_boxOk 10 ⟨5745, 5749, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_60 :
    ltS25_boxOk 10 ⟨5749, 5753, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_61 :
    ltS25_boxOk 10 ⟨5753, 5757, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_62 :
    ltS25_boxOk 10 ⟨5757, 5761, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_63 :
    ltS25_boxOk 10 ⟨5761, 5765, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_64 :
    ltS25_boxOk 10 ⟨5765, 5769, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_65 :
    ltS25_boxOk 10 ⟨5769, 5773, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_66 :
    ltS25_boxOk 10 ⟨5773, 5777, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_67 :
    ltS25_boxOk 10 ⟨5777, 5781, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_68 :
    ltS25_boxOk 10 ⟨5781, 5785, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_69 :
    ltS25_boxOk 10 ⟨5785, 5789, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_70 :
    ltS25_boxOk 10 ⟨5789, 5793, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_71 :
    ltS25_boxOk 10 ⟨5793, 5797, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_72 :
    ltS25_boxOk 10 ⟨5797, 5801, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_73 :
    ltS25_boxOk 10 ⟨5801, 5805, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_74 :
    ltS25_boxOk 10 ⟨5805, 5809, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_75 :
    ltS25_boxOk 10 ⟨5809, 5813, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_76 :
    ltS25_boxOk 10 ⟨5813, 5817, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_77 :
    ltS25_boxOk 10 ⟨5817, 5821, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_78 :
    ltS25_boxOk 10 ⟨5821, 5825, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_79 :
    ltS25_boxOk 10 ⟨5825, 5833, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_80 :
    ltS25_boxOk 10 ⟨5833, 5841, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_81 :
    ltS25_boxOk 10 ⟨5841, 5849, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_82 :
    ltS25_boxOk 10 ⟨5849, 5857, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_83 :
    ltS25_boxOk 10 ⟨5857, 5865, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_84 :
    ltS25_boxOk 10 ⟨5865, 5873, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_85 :
    ltS25_boxOk 10 ⟨5873, 5881, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_86 :
    ltS25_boxOk 10 ⟨5881, 5889, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_87 :
    ltS25_boxOk 10 ⟨5889, 5897, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_88 :
    ltS25_boxOk 10 ⟨5897, 5905, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_89 :
    ltS25_boxOk 10 ⟨5905, 5913, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_90 :
    ltS25_boxOk 10 ⟨5913, 5921, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_91 :
    ltS25_boxOk 10 ⟨5921, 5929, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_92 :
    ltS25_boxOk 10 ⟨5929, 5937, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_93 :
    ltS25_boxOk 10 ⟨5937, 5945, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_94 :
    ltS25_boxOk 10 ⟨5945, 5953, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_95 :
    ltS25_boxOk 10 ⟨5953, 5961, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_96 :
    ltS25_boxOk 10 ⟨5961, 5969, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_97 :
    ltS25_boxOk 10 ⟨5969, 5977, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_98 :
    ltS25_boxOk 10 ⟨5977, 5985, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_99 :
    ltS25_boxOk 10 ⟨5985, 5993, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_100 :
    ltS25_boxOk 10 ⟨5993, 6001, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_101 :
    ltS25_boxOk 10 ⟨6001, 6009, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_102 :
    ltS25_boxOk 10 ⟨6009, 6017, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_103 :
    ltS25_boxOk 10 ⟨6017, 6025, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_104 :
    ltS25_boxOk 10 ⟨6025, 6033, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_105 :
    ltS25_boxOk 10 ⟨6033, 6041, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_106 :
    ltS25_boxOk 10 ⟨6041, 6049, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_107 :
    ltS25_boxOk 10 ⟨6049, 6057, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_108 :
    ltS25_boxOk 10 ⟨6057, 6065, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_109 :
    ltS25_boxOk 10 ⟨6065, 6073, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_110 :
    ltS25_boxOk 10 ⟨6073, 6081, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_111 :
    ltS25_boxOk 10 ⟨6081, 6089, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_112 :
    ltS25_boxOk 10 ⟨6089, 6097, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_113 :
    ltS25_boxOk 10 ⟨6097, 6105, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_114 :
    ltS25_boxOk 10 ⟨6105, 6113, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_115 :
    ltS25_boxOk 10 ⟨6113, 6121, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_116 :
    ltS25_boxOk 10 ⟨6121, 6129, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_117 :
    ltS25_boxOk 10 ⟨6129, 6137, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_118 :
    ltS25_boxOk 10 ⟨6137, 6145, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_119 :
    ltS25_boxOk 10 ⟨6145, 6153, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_120 :
    ltS25_boxOk 10 ⟨6153, 6161, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_121 :
    ltS25_boxOk 10 ⟨6161, 6169, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_122 :
    ltS25_boxOk 10 ⟨6169, 6177, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_123 :
    ltS25_boxOk 10 ⟨6177, 6185, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_124 :
    ltS25_boxOk 10 ⟨6185, 6193, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_125 :
    ltS25_boxOk 10 ⟨6193, 6201, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_126 :
    ltS25_boxOk 10 ⟨6201, 6209, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_127 :
    ltS25_boxOk 10 ⟨6209, 6217, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_128 :
    ltS25_boxOk 10 ⟨6217, 6225, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_129 :
    ltS25_boxOk 10 ⟨6225, 6233, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_130 :
    ltS25_boxOk 10 ⟨6233, 6241, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_131 :
    ltS25_boxOk 10 ⟨6241, 6249, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_132 :
    ltS25_boxOk 10 ⟨6249, 6257, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_133 :
    ltS25_boxOk 10 ⟨6257, 6265, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_134 :
    ltS25_boxOk 10 ⟨6265, 6273, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_135 :
    ltS25_boxOk 10 ⟨6273, 6281, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_136 :
    ltS25_boxOk 10 ⟨6281, 6289, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_137 :
    ltS25_boxOk 10 ⟨6289, 6297, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_138 :
    ltS25_boxOk 10 ⟨6297, 6305, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_139 :
    ltS25_boxOk 10 ⟨6305, 6313, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_140 :
    ltS25_boxOk 10 ⟨6313, 6321, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_141 :
    ltS25_boxOk 10 ⟨6321, 6329, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_142 :
    ltS25_boxOk 10 ⟨6329, 6337, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_143 :
    ltS25_boxOk 10 ⟨6337, 6345, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_144 :
    ltS25_boxOk 10 ⟨6345, 6353, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_145 :
    ltS25_boxOk 10 ⟨6353, 6361, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_146 :
    ltS25_boxOk 10 ⟨6361, 6369, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_147 :
    ltS25_boxOk 10 ⟨6369, 6377, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_148 :
    ltS25_boxOk 10 ⟨6377, 6385, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_149 :
    ltS25_boxOk 10 ⟨6385, 6393, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_150 :
    ltS25_boxOk 10 ⟨6393, 6401, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_151 :
    ltS25_boxOk 10 ⟨6401, 6409, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_152 :
    ltS25_boxOk 10 ⟨6409, 6417, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_153 :
    ltS25_boxOk 10 ⟨6417, 6425, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_154 :
    ltS25_boxOk 10 ⟨6425, 6433, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_155 :
    ltS25_boxOk 10 ⟨6433, 6441, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_156 :
    ltS25_boxOk 10 ⟨6441, 6449, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_157 :
    ltS25_boxOk 10 ⟨6449, 6457, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_158 :
    ltS25_boxOk 10 ⟨6457, 6465, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_159 :
    ltS25_boxOk 10 ⟨6465, 6473, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_160 :
    ltS25_boxOk 10 ⟨6473, 6481, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_161 :
    ltS25_boxOk 10 ⟨6481, 6489, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_162 :
    ltS25_boxOk 10 ⟨6489, 6505, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_163 :
    ltS25_boxOk 10 ⟨6505, 6521, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_164 :
    ltS25_boxOk 10 ⟨6521, 6537, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_165 :
    ltS25_boxOk 10 ⟨6537, 6553, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_166 :
    ltS25_boxOk 10 ⟨6553, 6569, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_167 :
    ltS25_boxOk 10 ⟨6569, 6585, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_168 :
    ltS25_boxOk 10 ⟨6585, 6601, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_169 :
    ltS25_boxOk 10 ⟨6601, 6617, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_170 :
    ltS25_boxOk 10 ⟨6617, 6633, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_171 :
    ltS25_boxOk 10 ⟨6633, 6649, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_172 :
    ltS25_boxOk 10 ⟨6649, 6665, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_173 :
    ltS25_boxOk 10 ⟨6665, 6681, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_174 :
    ltS25_boxOk 10 ⟨6681, 6697, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_175 :
    ltS25_boxOk 10 ⟨6697, 6713, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_176 :
    ltS25_boxOk 10 ⟨6713, 6729, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_177 :
    ltS25_boxOk 10 ⟨6729, 6745, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_178 :
    ltS25_boxOk 10 ⟨6745, 6761, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_179 :
    ltS25_boxOk 10 ⟨6761, 6777, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_180 :
    ltS25_boxOk 10 ⟨6777, 6793, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_181 :
    ltS25_boxOk 10 ⟨6793, 6809, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_182 :
    ltS25_boxOk 10 ⟨6809, 6825, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_183 :
    ltS25_boxOk 10 ⟨6825, 6841, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_184 :
    ltS25_boxOk 10 ⟨6841, 6857, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_185 :
    ltS25_boxOk 10 ⟨6857, 6873, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_186 :
    ltS25_boxOk 10 ⟨6873, 6889, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_187 :
    ltS25_boxOk 10 ⟨6889, 6905, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_188 :
    ltS25_boxOk 10 ⟨6905, 6921, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_189 :
    ltS25_boxOk 10 ⟨6921, 6937, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_190 :
    ltS25_boxOk 10 ⟨6937, 6953, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_191 :
    ltS25_boxOk 10 ⟨6953, 6969, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_192 :
    ltS25_boxOk 10 ⟨6969, 6985, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_193 :
    ltS25_boxOk 10 ⟨6985, 7001, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_194 :
    ltS25_boxOk 10 ⟨7001, 7017, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_195 :
    ltS25_boxOk 10 ⟨7017, 7033, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_196 :
    ltS25_boxOk 10 ⟨7033, 7049, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_197 :
    ltS25_boxOk 10 ⟨7049, 7065, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_198 :
    ltS25_boxOk 10 ⟨7065, 7081, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_199 :
    ltS25_boxOk 10 ⟨7081, 7097, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_200 :
    ltS25_boxOk 10 ⟨7097, 7113, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_201 :
    ltS25_boxOk 10 ⟨7113, 7145, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_202 :
    ltS25_boxOk 10 ⟨7145, 7177, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_203 :
    ltS25_boxOk 10 ⟨7177, 7209, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_204 :
    ltS25_boxOk 10 ⟨7209, 7241, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_205 :
    ltS25_boxOk 10 ⟨7241, 7273, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_206 :
    ltS25_boxOk 10 ⟨7273, 7305, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_207 :
    ltS25_boxOk 10 ⟨7305, 7337, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_208 :
    ltS25_boxOk 10 ⟨7337, 7369, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_209 :
    ltS25_boxOk 10 ⟨7369, 7401, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_210 :
    ltS25_boxOk 10 ⟨7401, 7433, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_211 :
    ltS25_boxOk 10 ⟨7433, 7465, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_212 :
    ltS25_boxOk 10 ⟨7465, 7497, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_213 :
    ltS25_boxOk 10 ⟨7497, 7529, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_214 :
    ltS25_boxOk 10 ⟨7529, 7561, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_215 :
    ltS25_boxOk 10 ⟨7561, 7593, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_216 :
    ltS25_boxOk 10 ⟨7593, 7625, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_217 :
    ltS25_boxOk 10 ⟨7625, 7657, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_218 :
    ltS25_boxOk 10 ⟨7657, 7689, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_219 :
    ltS25_boxOk 10 ⟨7689, 7721, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_220 :
    ltS25_boxOk 10 ⟨7721, 7753, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_221 :
    ltS25_boxOk 10 ⟨7753, 7785, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_222 :
    ltS25_boxOk 10 ⟨7785, 7817, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_223 :
    ltS25_boxOk 10 ⟨7817, 7849, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_224 :
    ltS25_boxOk 10 ⟨7849, 7881, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_225 :
    ltS25_boxOk 10 ⟨7881, 7913, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_226 :
    ltS25_boxOk 10 ⟨7913, 7945, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_227 :
    ltS25_boxOk 10 ⟨7945, 7977, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_228 :
    ltS25_boxOk 10 ⟨7977, 8009, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_229 :
    ltS25_boxOk 10 ⟨8009, 8041, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_230 :
    ltS25_boxOk 10 ⟨8041, 8073, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_231 :
    ltS25_boxOk 10 ⟨8073, 8105, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_232 :
    ltS25_boxOk 10 ⟨8105, 8137, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_233 :
    ltS25_boxOk 10 ⟨8137, 8201, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_234 :
    ltS25_boxOk 10 ⟨8201, 8265, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_235 :
    ltS25_boxOk 10 ⟨8265, 8329, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_236 :
    ltS25_boxOk 10 ⟨8329, 8393, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_237 :
    ltS25_boxOk 10 ⟨8393, 8457, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_238 :
    ltS25_boxOk 10 ⟨8457, 8521, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_239 :
    ltS25_boxOk 10 ⟨8521, 8585, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_240 :
    ltS25_boxOk 10 ⟨8585, 8649, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_241 :
    ltS25_boxOk 10 ⟨8649, 8713, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_242 :
    ltS25_boxOk 10 ⟨8713, 8777, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_243 :
    ltS25_boxOk 10 ⟨8777, 8841, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_244 :
    ltS25_boxOk 10 ⟨8841, 8905, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_245 :
    ltS25_boxOk 10 ⟨8905, 8969, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_246 :
    ltS25_boxOk 10 ⟨8969, 9033, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_247 :
    ltS25_boxOk 10 ⟨9033, 9097, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_248 :
    ltS25_boxOk 10 ⟨9097, 9161, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_249 :
    ltS25_boxOk 10 ⟨9161, 9225, 512, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_250 :
    ltS25_boxOk 10 ⟨9225, 9289, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_251 :
    ltS25_boxOk 10 ⟨9289, 9353, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_252 :
    ltS25_boxOk 10 ⟨9353, 9417, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_253 :
    ltS25_boxOk 10 ⟨9417, 9481, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_254 :
    ltS25_boxOk 10 ⟨9481, 9545, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_255 :
    ltS25_boxOk 10 ⟨9545, 9609, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_256 :
    ltS25_boxOk 10 ⟨9609, 9673, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_257 :
    ltS25_boxOk 10 ⟨9673, 9737, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_258 :
    ltS25_boxOk 10 ⟨9737, 9801, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_259 :
    ltS25_boxOk 10 ⟨9801, 9865, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_260 :
    ltS25_boxOk 10 ⟨9865, 9929, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_261 :
    ltS25_boxOk 10 ⟨9929, 10057, 512, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_262 :
    ltS25_boxOk 10 ⟨10057, 10185, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_263 :
    ltS25_boxOk 10 ⟨10185, 10313, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_264 :
    ltS25_boxOk 10 ⟨10313, 10441, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_265 :
    ltS25_boxOk 10 ⟨10441, 10569, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_266 :
    ltS25_boxOk 10 ⟨10569, 10697, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_267 :
    ltS25_boxOk 10 ⟨10697, 10825, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_268 :
    ltS25_boxOk 10 ⟨10825, 10953, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_269 :
    ltS25_boxOk 10 ⟨10953, 11081, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_270 :
    ltS25_boxOk 10 ⟨11081, 11209, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_271 :
    ltS25_boxOk 10 ⟨11209, 11337, 512, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_272 :
    ltS25_boxOk 10 ⟨11337, 11465, 512, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_273 :
    ltS25_boxOk 10 ⟨11465, 11593, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_274 :
    ltS25_boxOk 10 ⟨11593, 11721, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_275 :
    ltS25_boxOk 10 ⟨11721, 11849, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_276 :
    ltS25_boxOk 10 ⟨11849, 11977, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_277 :
    ltS25_boxOk 10 ⟨11977, 12105, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_278 :
    ltS25_boxOk 10 ⟨12105, 12233, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_279 :
    ltS25_boxOk 10 ⟨12233, 12361, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_280 :
    ltS25_boxOk 10 ⟨12361, 12489, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_281 :
    ltS25_boxOk 10 ⟨12489, 12617, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_282 :
    ltS25_boxOk 10 ⟨12617, 12745, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_283 :
    ltS25_boxOk 10 ⟨12745, 12873, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_284 :
    ltS25_boxOk 10 ⟨12873, 13001, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_285 :
    ltS25_boxOk 10 ⟨13001, 13257, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_286 :
    ltS25_boxOk 10 ⟨13257, 13513, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_287 :
    ltS25_boxOk 10 ⟨13513, 13769, 512, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_288 :
    ltS25_boxOk 10 ⟨13769, 14025, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_289 :
    ltS25_boxOk 10 ⟨14025, 14281, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_290 :
    ltS25_boxOk 10 ⟨14281, 14537, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_291 :
    ltS25_boxOk 10 ⟨14537, 14793, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_292 :
    ltS25_boxOk 10 ⟨14793, 15049, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_293 :
    ltS25_boxOk 10 ⟨15049, 15305, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_294 :
    ltS25_boxOk 10 ⟨15305, 15561, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_295 :
    ltS25_boxOk 10 ⟨15561, 15817, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_296 :
    ltS25_boxOk 10 ⟨15817, 16073, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_297 :
    ltS25_boxOk 10 ⟨16073, 16329, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_298 :
    ltS25_boxOk 10 ⟨16329, 16585, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_299 :
    ltS25_boxOk 10 ⟨16585, 16841, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_300 :
    ltS25_boxOk 10 ⟨16841, 17097, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_301 :
    ltS25_boxOk 10 ⟨17097, 17353, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_302 :
    ltS25_boxOk 10 ⟨17353, 17609, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_303 :
    ltS25_boxOk 10 ⟨17609, 17865, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_304 :
    ltS25_boxOk 10 ⟨17865, 18121, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_305 :
    ltS25_boxOk 10 ⟨18121, 18377, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_306 :
    ltS25_boxOk 10 ⟨18377, 18889, 512, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_307 :
    ltS25_boxOk 10 ⟨18889, 19401, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_308 :
    ltS25_boxOk 10 ⟨19401, 19913, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_309 :
    ltS25_boxOk 10 ⟨19913, 20425, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_310 :
    ltS25_boxOk 10 ⟨20425, 20937, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_311 :
    ltS25_boxOk 10 ⟨20937, 21449, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_312 :
    ltS25_boxOk 10 ⟨21449, 21961, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_313 :
    ltS25_boxOk 10 ⟨21961, 22473, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_314 :
    ltS25_boxOk 10 ⟨22473, 22985, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_315 :
    ltS25_boxOk 10 ⟨22985, 23497, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_316 :
    ltS25_boxOk 10 ⟨23497, 24009, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_317 :
    ltS25_boxOk 10 ⟨24009, 24521, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_318 :
    ltS25_boxOk 10 ⟨24521, 25033, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_319 :
    ltS25_boxOk 10 ⟨25033, 25545, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_320 :
    ltS25_boxOk 10 ⟨25545, 26057, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_321 :
    ltS25_boxOk 10 ⟨26057, 26569, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_322 :
    ltS25_boxOk 10 ⟨26569, 27081, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_323 :
    ltS25_boxOk 10 ⟨27081, 27593, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_324 :
    ltS25_boxOk 10 ⟨27593, 28105, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_325 :
    ltS25_boxOk 10 ⟨28105, 28617, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_326 :
    ltS25_boxOk 10 ⟨28617, 29641, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_327 :
    ltS25_boxOk 10 ⟨29641, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      5749 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      11 1 (ltS25_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_59 <|
  hr
private theorem ltS25_sp10_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      6153 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      5749 512 (ltS25_sp10_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_119 <|
  hr
private theorem ltS25_sp10_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      6777 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      6153 512 (ltS25_sp10_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_179 <|
  hr
private theorem ltS25_sp10_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      8585 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      6777 512 (ltS25_sp10_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_239 <|
  hr
private theorem ltS25_sp10_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      16841 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      8585 512 (ltS25_sp10_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_299 <|
  hr
private theorem ltS25_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      16841 512 ltS25_sp10_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp10_327 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS25_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      10 60 1
      11 1 ltS25_sp10_boxes = true :=
  ltS25_sp10_ok_s0 <|
  ltS25_sp10_ok_s1 <|
  ltS25_sp10_ok_s2 <|
  ltS25_sp10_ok_s3 <|
  ltS25_sp10_ok_s4 <|
  ltS25_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
