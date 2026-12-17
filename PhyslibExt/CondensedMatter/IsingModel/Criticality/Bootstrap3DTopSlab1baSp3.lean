/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baCore

/-!
# Single-Correlator Spinning Continuum Chunk 3 for `[0.51805, 0.518225] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `top_1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1ba_sp8_0 :
    top_1ba_boxOk 8 ⟨4608, 4609, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_1 :
    top_1ba_boxOk 8 ⟨4609, 4611, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_2 :
    top_1ba_boxOk 8 ⟨4611, 4613, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_3 :
    top_1ba_boxOk 8 ⟨4613, 4617, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_4 :
    top_1ba_boxOk 8 ⟨4617, 4621, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_5 :
    top_1ba_boxOk 8 ⟨4621, 4625, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_6 :
    top_1ba_boxOk 8 ⟨4625, 4629, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_7 :
    top_1ba_boxOk 8 ⟨4629, 4633, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_8 :
    top_1ba_boxOk 8 ⟨4633, 4641, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_9 :
    top_1ba_boxOk 8 ⟨4641, 4649, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_10 :
    top_1ba_boxOk 8 ⟨4649, 4657, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_11 :
    top_1ba_boxOk 8 ⟨4657, 4665, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_12 :
    top_1ba_boxOk 8 ⟨4665, 4673, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_13 :
    top_1ba_boxOk 8 ⟨4673, 4681, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_14 :
    top_1ba_boxOk 8 ⟨4681, 4689, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_15 :
    top_1ba_boxOk 8 ⟨4689, 4697, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_16 :
    top_1ba_boxOk 8 ⟨4697, 4705, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_17 :
    top_1ba_boxOk 8 ⟨4705, 4713, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_18 :
    top_1ba_boxOk 8 ⟨4713, 4721, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_19 :
    top_1ba_boxOk 8 ⟨4721, 4737, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_20 :
    top_1ba_boxOk 8 ⟨4737, 4753, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_21 :
    top_1ba_boxOk 8 ⟨4753, 4769, 512, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_22 :
    top_1ba_boxOk 8 ⟨4769, 4785, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_23 :
    top_1ba_boxOk 8 ⟨4785, 4801, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_24 :
    top_1ba_boxOk 8 ⟨4801, 4817, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_25 :
    top_1ba_boxOk 8 ⟨4817, 4833, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_26 :
    top_1ba_boxOk 8 ⟨4833, 4849, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_27 :
    top_1ba_boxOk 8 ⟨4849, 4865, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_28 :
    top_1ba_boxOk 8 ⟨4865, 4881, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_29 :
    top_1ba_boxOk 8 ⟨4881, 4897, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_30 :
    top_1ba_boxOk 8 ⟨4897, 4913, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_31 :
    top_1ba_boxOk 8 ⟨4913, 4929, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_32 :
    top_1ba_boxOk 8 ⟨4929, 4945, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_33 :
    top_1ba_boxOk 8 ⟨4945, 4961, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_34 :
    top_1ba_boxOk 8 ⟨4961, 4977, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_35 :
    top_1ba_boxOk 8 ⟨4977, 4993, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_36 :
    top_1ba_boxOk 8 ⟨4993, 5009, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_37 :
    top_1ba_boxOk 8 ⟨5009, 5025, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_38 :
    top_1ba_boxOk 8 ⟨5025, 5041, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_39 :
    top_1ba_boxOk 8 ⟨5041, 5057, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_40 :
    top_1ba_boxOk 8 ⟨5057, 5073, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_41 :
    top_1ba_boxOk 8 ⟨5073, 5089, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_42 :
    top_1ba_boxOk 8 ⟨5089, 5105, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_43 :
    top_1ba_boxOk 8 ⟨5105, 5121, 512, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_44 :
    top_1ba_boxOk 8 ⟨5121, 5137, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_45 :
    top_1ba_boxOk 8 ⟨5137, 5153, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_46 :
    top_1ba_boxOk 8 ⟨5153, 5169, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_47 :
    top_1ba_boxOk 8 ⟨5169, 5185, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_48 :
    top_1ba_boxOk 8 ⟨5185, 5201, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_49 :
    top_1ba_boxOk 8 ⟨5201, 5217, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_50 :
    top_1ba_boxOk 8 ⟨5217, 5233, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_51 :
    top_1ba_boxOk 8 ⟨5233, 5249, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_52 :
    top_1ba_boxOk 8 ⟨5249, 5265, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_53 :
    top_1ba_boxOk 8 ⟨5265, 5281, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_54 :
    top_1ba_boxOk 8 ⟨5281, 5297, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_55 :
    top_1ba_boxOk 8 ⟨5297, 5313, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_56 :
    top_1ba_boxOk 8 ⟨5313, 5329, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_57 :
    top_1ba_boxOk 8 ⟨5329, 5345, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_58 :
    top_1ba_boxOk 8 ⟨5345, 5361, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_59 :
    top_1ba_boxOk 8 ⟨5361, 5377, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_60 :
    top_1ba_boxOk 8 ⟨5377, 5393, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_61 :
    top_1ba_boxOk 8 ⟨5393, 5409, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_62 :
    top_1ba_boxOk 8 ⟨5409, 5425, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_63 :
    top_1ba_boxOk 8 ⟨5425, 5441, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_64 :
    top_1ba_boxOk 8 ⟨5441, 5457, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_65 :
    top_1ba_boxOk 8 ⟨5457, 5473, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_66 :
    top_1ba_boxOk 8 ⟨5473, 5489, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_67 :
    top_1ba_boxOk 8 ⟨5489, 5505, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_68 :
    top_1ba_boxOk 8 ⟨5505, 5521, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_69 :
    top_1ba_boxOk 8 ⟨5521, 5537, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_70 :
    top_1ba_boxOk 8 ⟨5537, 5553, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_71 :
    top_1ba_boxOk 8 ⟨5553, 5569, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_72 :
    top_1ba_boxOk 8 ⟨5569, 5585, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_73 :
    top_1ba_boxOk 8 ⟨5585, 5601, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_74 :
    top_1ba_boxOk 8 ⟨5601, 5617, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_75 :
    top_1ba_boxOk 8 ⟨5617, 5633, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_76 :
    top_1ba_boxOk 8 ⟨5633, 5649, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_77 :
    top_1ba_boxOk 8 ⟨5649, 5665, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_78 :
    top_1ba_boxOk 8 ⟨5665, 5681, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_79 :
    top_1ba_boxOk 8 ⟨5681, 5697, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_80 :
    top_1ba_boxOk 8 ⟨5697, 5713, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_81 :
    top_1ba_boxOk 8 ⟨5713, 5729, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_82 :
    top_1ba_boxOk 8 ⟨5729, 5745, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_83 :
    top_1ba_boxOk 8 ⟨5745, 5761, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_84 :
    top_1ba_boxOk 8 ⟨5761, 5777, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_85 :
    top_1ba_boxOk 8 ⟨5777, 5793, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_86 :
    top_1ba_boxOk 8 ⟨5793, 5809, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_87 :
    top_1ba_boxOk 8 ⟨5809, 5825, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_88 :
    top_1ba_boxOk 8 ⟨5825, 5841, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_89 :
    top_1ba_boxOk 8 ⟨5841, 5857, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_90 :
    top_1ba_boxOk 8 ⟨5857, 5873, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_91 :
    top_1ba_boxOk 8 ⟨5873, 5889, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_92 :
    top_1ba_boxOk 8 ⟨5889, 5905, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_93 :
    top_1ba_boxOk 8 ⟨5905, 5921, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_94 :
    top_1ba_boxOk 8 ⟨5921, 5937, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_95 :
    top_1ba_boxOk 8 ⟨5937, 5953, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_96 :
    top_1ba_boxOk 8 ⟨5953, 5969, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_97 :
    top_1ba_boxOk 8 ⟨5969, 6001, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_98 :
    top_1ba_boxOk 8 ⟨6001, 6033, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_99 :
    top_1ba_boxOk 8 ⟨6033, 6065, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_100 :
    top_1ba_boxOk 8 ⟨6065, 6097, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_101 :
    top_1ba_boxOk 8 ⟨6097, 6129, 512, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_102 :
    top_1ba_boxOk 8 ⟨6129, 6161, 512, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_103 :
    top_1ba_boxOk 8 ⟨6161, 6193, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_104 :
    top_1ba_boxOk 8 ⟨6193, 6225, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_105 :
    top_1ba_boxOk 8 ⟨6225, 6257, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_106 :
    top_1ba_boxOk 8 ⟨6257, 6289, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_107 :
    top_1ba_boxOk 8 ⟨6289, 6321, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_108 :
    top_1ba_boxOk 8 ⟨6321, 6353, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_109 :
    top_1ba_boxOk 8 ⟨6353, 6385, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_110 :
    top_1ba_boxOk 8 ⟨6385, 6417, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_111 :
    top_1ba_boxOk 8 ⟨6417, 6449, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_112 :
    top_1ba_boxOk 8 ⟨6449, 6513, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_113 :
    top_1ba_boxOk 8 ⟨6513, 6577, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_114 :
    top_1ba_boxOk 8 ⟨6577, 6641, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_115 :
    top_1ba_boxOk 8 ⟨6641, 6705, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_116 :
    top_1ba_boxOk 8 ⟨6705, 6769, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_117 :
    top_1ba_boxOk 8 ⟨6769, 6833, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_118 :
    top_1ba_boxOk 8 ⟨6833, 6897, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_119 :
    top_1ba_boxOk 8 ⟨6897, 6961, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_120 :
    top_1ba_boxOk 8 ⟨6961, 7025, 512, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_121 :
    top_1ba_boxOk 8 ⟨7025, 7089, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_122 :
    top_1ba_boxOk 8 ⟨7089, 7153, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_123 :
    top_1ba_boxOk 8 ⟨7153, 7217, 512, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_124 :
    top_1ba_boxOk 8 ⟨7217, 7281, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_125 :
    top_1ba_boxOk 8 ⟨7281, 7345, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_126 :
    top_1ba_boxOk 8 ⟨7345, 7473, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_127 :
    top_1ba_boxOk 8 ⟨7473, 7601, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_128 :
    top_1ba_boxOk 8 ⟨7601, 7729, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_129 :
    top_1ba_boxOk 8 ⟨7729, 7857, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_130 :
    top_1ba_boxOk 8 ⟨7857, 7985, 512, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_131 :
    top_1ba_boxOk 8 ⟨7985, 8113, 512, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_132 :
    top_1ba_boxOk 8 ⟨8113, 8241, 512, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_133 :
    top_1ba_boxOk 8 ⟨8241, 8369, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_134 :
    top_1ba_boxOk 8 ⟨8369, 8497, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_135 :
    top_1ba_boxOk 8 ⟨8497, 8625, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_136 :
    top_1ba_boxOk 8 ⟨8625, 8753, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_137 :
    top_1ba_boxOk 8 ⟨8753, 8881, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_138 :
    top_1ba_boxOk 8 ⟨8881, 9009, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_139 :
    top_1ba_boxOk 8 ⟨9009, 9137, 512, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_140 :
    top_1ba_boxOk 8 ⟨9137, 9393, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_141 :
    top_1ba_boxOk 8 ⟨9393, 9649, 512, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_142 :
    top_1ba_boxOk 8 ⟨9649, 9905, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_143 :
    top_1ba_boxOk 8 ⟨9905, 10161, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_144 :
    top_1ba_boxOk 8 ⟨10161, 10417, 512, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_145 :
    top_1ba_boxOk 8 ⟨10417, 10673, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_146 :
    top_1ba_boxOk 8 ⟨10673, 10929, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_147 :
    top_1ba_boxOk 8 ⟨10929, 11185, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_148 :
    top_1ba_boxOk 8 ⟨11185, 11441, 512, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_149 :
    top_1ba_boxOk 8 ⟨11441, 11697, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_150 :
    top_1ba_boxOk 8 ⟨11697, 11953, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_151 :
    top_1ba_boxOk 8 ⟨11953, 12209, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_152 :
    top_1ba_boxOk 8 ⟨12209, 12465, 512, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_153 :
    top_1ba_boxOk 8 ⟨12465, 12977, 512, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_154 :
    top_1ba_boxOk 8 ⟨12977, 13489, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_155 :
    top_1ba_boxOk 8 ⟨13489, 14001, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_156 :
    top_1ba_boxOk 8 ⟨14001, 14513, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_157 :
    top_1ba_boxOk 8 ⟨14513, 15025, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_158 :
    top_1ba_boxOk 8 ⟨15025, 15537, 512, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_159 :
    top_1ba_boxOk 8 ⟨15537, 16049, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_160 :
    top_1ba_boxOk 8 ⟨16049, 16561, 512, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_161 :
    top_1ba_boxOk 8 ⟨16561, 17073, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_162 :
    top_1ba_boxOk 8 ⟨17073, 17585, 512, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_163 :
    top_1ba_boxOk 8 ⟨17585, 18097, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_164 :
    top_1ba_boxOk 8 ⟨18097, 18609, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_165 :
    top_1ba_boxOk 8 ⟨18609, 19633, 512, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_166 :
    top_1ba_boxOk 8 ⟨19633, 20657, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_167 :
    top_1ba_boxOk 8 ⟨20657, 21681, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_168 :
    top_1ba_boxOk 8 ⟨21681, 22705, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_169 :
    top_1ba_boxOk 8 ⟨22705, 23729, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_170 :
    top_1ba_boxOk 8 ⟨23729, 24753, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_171 :
    top_1ba_boxOk 8 ⟨24753, 25777, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_172 :
    top_1ba_boxOk 8 ⟨25777, 26801, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_173 :
    top_1ba_boxOk 8 ⟨26801, 27825, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_174 :
    top_1ba_boxOk 8 ⟨27825, 28849, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_175 :
    top_1ba_boxOk 8 ⟨28849, 30720, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      8 60 1
      5377 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      8 60 1
      9 1 (top_1ba_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_59 <|
  hr
private theorem top_1ba_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      8 60 1
      6961 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      8 60 1
      5377 512 (top_1ba_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_119 <|
  hr
private theorem top_1ba_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      8 60 1
      6961 512 top_1ba_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp8_175 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_1ba_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      8 60 1
      9 1 top_1ba_sp8_boxes = true :=
  top_1ba_sp8_ok_s0 <|
  top_1ba_sp8_ok_s1 <|
  top_1ba_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
