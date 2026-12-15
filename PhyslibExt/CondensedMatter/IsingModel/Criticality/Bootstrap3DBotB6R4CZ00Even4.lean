/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4CZ00Core

/-!
# Mixed Even Chunk 4 for `[0.51735,0.5177]x[1.399,1.3991]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `b6r4cz_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4cz_00_ev8_0 :
    b6r4cz_00_evBoxOk 8 ⟨2304, 2305, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_1 :
    b6r4cz_00_evBoxOk 8 ⟨2305, 2306, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_2 :
    b6r4cz_00_evBoxOk 8 ⟨2306, 2307, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_3 :
    b6r4cz_00_evBoxOk 8 ⟨2307, 2308, 256, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_4 :
    b6r4cz_00_evBoxOk 8 ⟨4616, 4617, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_5 :
    b6r4cz_00_evBoxOk 8 ⟨4617, 4618, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_6 :
    b6r4cz_00_evBoxOk 8 ⟨4618, 4619, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_7 :
    b6r4cz_00_evBoxOk 8 ⟨4619, 4620, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_8 :
    b6r4cz_00_evBoxOk 8 ⟨4620, 4621, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_9 :
    b6r4cz_00_evBoxOk 8 ⟨4621, 4622, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_10 :
    b6r4cz_00_evBoxOk 8 ⟨4622, 4623, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_11 :
    b6r4cz_00_evBoxOk 8 ⟨4623, 4625, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_12 :
    b6r4cz_00_evBoxOk 8 ⟨4625, 4627, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_13 :
    b6r4cz_00_evBoxOk 8 ⟨4627, 4629, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_14 :
    b6r4cz_00_evBoxOk 8 ⟨4629, 4633, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_15 :
    b6r4cz_00_evBoxOk 8 ⟨4633, 4637, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_16 :
    b6r4cz_00_evBoxOk 8 ⟨4637, 4641, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_17 :
    b6r4cz_00_evBoxOk 8 ⟨4641, 4645, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_18 :
    b6r4cz_00_evBoxOk 8 ⟨4645, 4653, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_19 :
    b6r4cz_00_evBoxOk 8 ⟨4653, 4661, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_20 :
    b6r4cz_00_evBoxOk 8 ⟨4661, 4669, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_21 :
    b6r4cz_00_evBoxOk 8 ⟨4669, 4677, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_22 :
    b6r4cz_00_evBoxOk 8 ⟨4677, 4685, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_23 :
    b6r4cz_00_evBoxOk 8 ⟨4685, 4693, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_24 :
    b6r4cz_00_evBoxOk 8 ⟨4693, 4701, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_25 :
    b6r4cz_00_evBoxOk 8 ⟨4701, 4709, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_26 :
    b6r4cz_00_evBoxOk 8 ⟨4709, 4717, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_27 :
    b6r4cz_00_evBoxOk 8 ⟨4717, 4725, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_28 :
    b6r4cz_00_evBoxOk 8 ⟨4725, 4741, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_29 :
    b6r4cz_00_evBoxOk 8 ⟨4741, 4757, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_30 :
    b6r4cz_00_evBoxOk 8 ⟨4757, 4773, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_31 :
    b6r4cz_00_evBoxOk 8 ⟨4773, 4789, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_32 :
    b6r4cz_00_evBoxOk 8 ⟨4789, 4805, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_33 :
    b6r4cz_00_evBoxOk 8 ⟨4805, 4821, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_34 :
    b6r4cz_00_evBoxOk 8 ⟨4821, 4837, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_35 :
    b6r4cz_00_evBoxOk 8 ⟨4837, 4853, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_36 :
    b6r4cz_00_evBoxOk 8 ⟨4853, 4869, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_37 :
    b6r4cz_00_evBoxOk 8 ⟨4869, 4885, 512, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_38 :
    b6r4cz_00_evBoxOk 8 ⟨4885, 4893, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_39 :
    b6r4cz_00_evBoxOk 8 ⟨4893, 4901, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_40 :
    b6r4cz_00_evBoxOk 8 ⟨4901, 4909, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_41 :
    b6r4cz_00_evBoxOk 8 ⟨4909, 4917, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_42 :
    b6r4cz_00_evBoxOk 8 ⟨4917, 4925, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_43 :
    b6r4cz_00_evBoxOk 8 ⟨4925, 4933, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_44 :
    b6r4cz_00_evBoxOk 8 ⟨4933, 4941, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_45 :
    b6r4cz_00_evBoxOk 8 ⟨4941, 4949, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_46 :
    b6r4cz_00_evBoxOk 8 ⟨4949, 4957, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_47 :
    b6r4cz_00_evBoxOk 8 ⟨4957, 4965, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_48 :
    b6r4cz_00_evBoxOk 8 ⟨4965, 4973, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_49 :
    b6r4cz_00_evBoxOk 8 ⟨4973, 4981, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_50 :
    b6r4cz_00_evBoxOk 8 ⟨4981, 4989, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_51 :
    b6r4cz_00_evBoxOk 8 ⟨4989, 4997, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_52 :
    b6r4cz_00_evBoxOk 8 ⟨4997, 5005, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_53 :
    b6r4cz_00_evBoxOk 8 ⟨5005, 5013, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_54 :
    b6r4cz_00_evBoxOk 8 ⟨5013, 5021, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_55 :
    b6r4cz_00_evBoxOk 8 ⟨5021, 5029, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_56 :
    b6r4cz_00_evBoxOk 8 ⟨5029, 5033, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_57 :
    b6r4cz_00_evBoxOk 8 ⟨5033, 5037, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_58 :
    b6r4cz_00_evBoxOk 8 ⟨5037, 5041, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_59 :
    b6r4cz_00_evBoxOk 8 ⟨5041, 5045, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_60 :
    b6r4cz_00_evBoxOk 8 ⟨5045, 5049, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_61 :
    b6r4cz_00_evBoxOk 8 ⟨5049, 5053, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_62 :
    b6r4cz_00_evBoxOk 8 ⟨5053, 5057, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_63 :
    b6r4cz_00_evBoxOk 8 ⟨5057, 5061, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_64 :
    b6r4cz_00_evBoxOk 8 ⟨5061, 5065, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_65 :
    b6r4cz_00_evBoxOk 8 ⟨5065, 5069, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_66 :
    b6r4cz_00_evBoxOk 8 ⟨5069, 5073, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_67 :
    b6r4cz_00_evBoxOk 8 ⟨5073, 5077, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_68 :
    b6r4cz_00_evBoxOk 8 ⟨5077, 5081, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_69 :
    b6r4cz_00_evBoxOk 8 ⟨5081, 5085, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_70 :
    b6r4cz_00_evBoxOk 8 ⟨5085, 5089, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_71 :
    b6r4cz_00_evBoxOk 8 ⟨5089, 5093, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_72 :
    b6r4cz_00_evBoxOk 8 ⟨5093, 5097, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_73 :
    b6r4cz_00_evBoxOk 8 ⟨5097, 5101, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_74 :
    b6r4cz_00_evBoxOk 8 ⟨5101, 5105, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_75 :
    b6r4cz_00_evBoxOk 8 ⟨5105, 5109, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_76 :
    b6r4cz_00_evBoxOk 8 ⟨5109, 5113, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_77 :
    b6r4cz_00_evBoxOk 8 ⟨5113, 5121, 512, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_78 :
    b6r4cz_00_evBoxOk 8 ⟨5121, 5129, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_79 :
    b6r4cz_00_evBoxOk 8 ⟨5129, 5137, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_80 :
    b6r4cz_00_evBoxOk 8 ⟨5137, 5145, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_81 :
    b6r4cz_00_evBoxOk 8 ⟨5145, 5153, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_82 :
    b6r4cz_00_evBoxOk 8 ⟨5153, 5161, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_83 :
    b6r4cz_00_evBoxOk 8 ⟨5161, 5169, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_84 :
    b6r4cz_00_evBoxOk 8 ⟨5169, 5177, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_85 :
    b6r4cz_00_evBoxOk 8 ⟨5177, 5185, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_86 :
    b6r4cz_00_evBoxOk 8 ⟨5185, 5193, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_87 :
    b6r4cz_00_evBoxOk 8 ⟨5193, 5201, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_88 :
    b6r4cz_00_evBoxOk 8 ⟨5201, 5209, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_89 :
    b6r4cz_00_evBoxOk 8 ⟨5209, 5217, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_90 :
    b6r4cz_00_evBoxOk 8 ⟨5217, 5233, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_91 :
    b6r4cz_00_evBoxOk 8 ⟨5233, 5249, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_92 :
    b6r4cz_00_evBoxOk 8 ⟨5249, 5265, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_93 :
    b6r4cz_00_evBoxOk 8 ⟨5265, 5281, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_94 :
    b6r4cz_00_evBoxOk 8 ⟨5281, 5297, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_95 :
    b6r4cz_00_evBoxOk 8 ⟨5297, 5313, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_96 :
    b6r4cz_00_evBoxOk 8 ⟨5313, 5329, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_97 :
    b6r4cz_00_evBoxOk 8 ⟨5329, 5345, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_98 :
    b6r4cz_00_evBoxOk 8 ⟨5345, 5361, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_99 :
    b6r4cz_00_evBoxOk 8 ⟨5361, 5377, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_100 :
    b6r4cz_00_evBoxOk 8 ⟨5377, 5393, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_101 :
    b6r4cz_00_evBoxOk 8 ⟨5393, 5409, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_102 :
    b6r4cz_00_evBoxOk 8 ⟨5409, 5425, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_103 :
    b6r4cz_00_evBoxOk 8 ⟨5425, 5441, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_104 :
    b6r4cz_00_evBoxOk 8 ⟨5441, 5457, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_105 :
    b6r4cz_00_evBoxOk 8 ⟨5457, 5473, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_106 :
    b6r4cz_00_evBoxOk 8 ⟨5473, 5489, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_107 :
    b6r4cz_00_evBoxOk 8 ⟨5489, 5505, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_108 :
    b6r4cz_00_evBoxOk 8 ⟨5505, 5521, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_109 :
    b6r4cz_00_evBoxOk 8 ⟨5521, 5537, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_110 :
    b6r4cz_00_evBoxOk 8 ⟨5537, 5553, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_111 :
    b6r4cz_00_evBoxOk 8 ⟨5553, 5569, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_112 :
    b6r4cz_00_evBoxOk 8 ⟨5569, 5585, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_113 :
    b6r4cz_00_evBoxOk 8 ⟨5585, 5601, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_114 :
    b6r4cz_00_evBoxOk 8 ⟨5601, 5609, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_115 :
    b6r4cz_00_evBoxOk 8 ⟨5609, 5617, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_116 :
    b6r4cz_00_evBoxOk 8 ⟨5617, 5625, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_117 :
    b6r4cz_00_evBoxOk 8 ⟨5625, 5633, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_118 :
    b6r4cz_00_evBoxOk 8 ⟨5633, 5641, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_119 :
    b6r4cz_00_evBoxOk 8 ⟨5641, 5649, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_120 :
    b6r4cz_00_evBoxOk 8 ⟨5649, 5657, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_121 :
    b6r4cz_00_evBoxOk 8 ⟨5657, 5665, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_122 :
    b6r4cz_00_evBoxOk 8 ⟨5665, 5673, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_123 :
    b6r4cz_00_evBoxOk 8 ⟨5673, 5681, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_124 :
    b6r4cz_00_evBoxOk 8 ⟨5681, 5685, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_125 :
    b6r4cz_00_evBoxOk 8 ⟨5685, 5689, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_126 :
    b6r4cz_00_evBoxOk 8 ⟨5689, 5693, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_127 :
    b6r4cz_00_evBoxOk 8 ⟨5693, 5697, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_128 :
    b6r4cz_00_evBoxOk 8 ⟨5697, 5701, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_129 :
    b6r4cz_00_evBoxOk 8 ⟨5701, 5705, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_130 :
    b6r4cz_00_evBoxOk 8 ⟨5705, 5709, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_131 :
    b6r4cz_00_evBoxOk 8 ⟨5709, 5713, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_132 :
    b6r4cz_00_evBoxOk 8 ⟨5713, 5715, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_133 :
    b6r4cz_00_evBoxOk 8 ⟨5715, 5717, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_134 :
    b6r4cz_00_evBoxOk 8 ⟨5717, 5719, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_135 :
    b6r4cz_00_evBoxOk 8 ⟨5719, 5721, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_136 :
    b6r4cz_00_evBoxOk 8 ⟨5721, 5723, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_137 :
    b6r4cz_00_evBoxOk 8 ⟨5723, 5725, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_138 :
    b6r4cz_00_evBoxOk 8 ⟨5725, 5729, 512, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_139 :
    b6r4cz_00_evBoxOk 8 ⟨5729, 5733, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_140 :
    b6r4cz_00_evBoxOk 8 ⟨5733, 5737, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_141 :
    b6r4cz_00_evBoxOk 8 ⟨5737, 5741, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_142 :
    b6r4cz_00_evBoxOk 8 ⟨5741, 5745, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_143 :
    b6r4cz_00_evBoxOk 8 ⟨5745, 5749, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_144 :
    b6r4cz_00_evBoxOk 8 ⟨5749, 5753, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_145 :
    b6r4cz_00_evBoxOk 8 ⟨5753, 5757, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_146 :
    b6r4cz_00_evBoxOk 8 ⟨5757, 5765, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_147 :
    b6r4cz_00_evBoxOk 8 ⟨5765, 5773, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_148 :
    b6r4cz_00_evBoxOk 8 ⟨5773, 5781, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_149 :
    b6r4cz_00_evBoxOk 8 ⟨5781, 5789, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_150 :
    b6r4cz_00_evBoxOk 8 ⟨5789, 5797, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_151 :
    b6r4cz_00_evBoxOk 8 ⟨5797, 5805, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_152 :
    b6r4cz_00_evBoxOk 8 ⟨5805, 5813, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_153 :
    b6r4cz_00_evBoxOk 8 ⟨5813, 5821, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_154 :
    b6r4cz_00_evBoxOk 8 ⟨5821, 5829, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_155 :
    b6r4cz_00_evBoxOk 8 ⟨5829, 5845, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_156 :
    b6r4cz_00_evBoxOk 8 ⟨5845, 5861, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_157 :
    b6r4cz_00_evBoxOk 8 ⟨5861, 5877, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_158 :
    b6r4cz_00_evBoxOk 8 ⟨5877, 5893, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_159 :
    b6r4cz_00_evBoxOk 8 ⟨5893, 5909, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_160 :
    b6r4cz_00_evBoxOk 8 ⟨5909, 5925, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_161 :
    b6r4cz_00_evBoxOk 8 ⟨5925, 5941, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_162 :
    b6r4cz_00_evBoxOk 8 ⟨5941, 5957, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_163 :
    b6r4cz_00_evBoxOk 8 ⟨5957, 5973, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_164 :
    b6r4cz_00_evBoxOk 8 ⟨5973, 5989, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_165 :
    b6r4cz_00_evBoxOk 8 ⟨5989, 6005, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_166 :
    b6r4cz_00_evBoxOk 8 ⟨6005, 6037, 512, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_167 :
    b6r4cz_00_evBoxOk 8 ⟨6037, 6069, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_168 :
    b6r4cz_00_evBoxOk 8 ⟨6069, 6101, 512, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_169 :
    b6r4cz_00_evBoxOk 8 ⟨6101, 6133, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_170 :
    b6r4cz_00_evBoxOk 8 ⟨6133, 6165, 512, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_171 :
    b6r4cz_00_evBoxOk 8 ⟨6165, 6197, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_172 :
    b6r4cz_00_evBoxOk 8 ⟨6197, 6229, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_173 :
    b6r4cz_00_evBoxOk 8 ⟨6229, 6261, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_174 :
    b6r4cz_00_evBoxOk 8 ⟨6261, 6293, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_175 :
    b6r4cz_00_evBoxOk 8 ⟨6293, 6325, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_176 :
    b6r4cz_00_evBoxOk 8 ⟨6325, 6357, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_177 :
    b6r4cz_00_evBoxOk 8 ⟨6357, 6389, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_178 :
    b6r4cz_00_evBoxOk 8 ⟨6389, 6421, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_179 :
    b6r4cz_00_evBoxOk 8 ⟨6421, 6453, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_180 :
    b6r4cz_00_evBoxOk 8 ⟨6453, 6517, 512, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_181 :
    b6r4cz_00_evBoxOk 8 ⟨6517, 6581, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_182 :
    b6r4cz_00_evBoxOk 8 ⟨6581, 6645, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_183 :
    b6r4cz_00_evBoxOk 8 ⟨6645, 6709, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_184 :
    b6r4cz_00_evBoxOk 8 ⟨6709, 6773, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_185 :
    b6r4cz_00_evBoxOk 8 ⟨6773, 6837, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_186 :
    b6r4cz_00_evBoxOk 8 ⟨6837, 6901, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_187 :
    b6r4cz_00_evBoxOk 8 ⟨6901, 6965, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_188 :
    b6r4cz_00_evBoxOk 8 ⟨6965, 7029, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_189 :
    b6r4cz_00_evBoxOk 8 ⟨7029, 7093, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_190 :
    b6r4cz_00_evBoxOk 8 ⟨7093, 7157, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_191 :
    b6r4cz_00_evBoxOk 8 ⟨7157, 7221, 512, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_192 :
    b6r4cz_00_evBoxOk 8 ⟨7221, 7285, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_193 :
    b6r4cz_00_evBoxOk 8 ⟨7285, 7349, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_194 :
    b6r4cz_00_evBoxOk 8 ⟨7349, 7413, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_195 :
    b6r4cz_00_evBoxOk 8 ⟨7413, 7477, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_196 :
    b6r4cz_00_evBoxOk 8 ⟨7477, 7541, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_197 :
    b6r4cz_00_evBoxOk 8 ⟨7541, 7605, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_198 :
    b6r4cz_00_evBoxOk 8 ⟨7605, 7669, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_199 :
    b6r4cz_00_evBoxOk 8 ⟨7669, 7733, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_200 :
    b6r4cz_00_evBoxOk 8 ⟨7733, 7797, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_201 :
    b6r4cz_00_evBoxOk 8 ⟨7797, 7861, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_202 :
    b6r4cz_00_evBoxOk 8 ⟨7861, 7925, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_203 :
    b6r4cz_00_evBoxOk 8 ⟨7925, 7989, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_204 :
    b6r4cz_00_evBoxOk 8 ⟨7989, 8053, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_205 :
    b6r4cz_00_evBoxOk 8 ⟨8053, 8117, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_206 :
    b6r4cz_00_evBoxOk 8 ⟨8117, 8181, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_207 :
    b6r4cz_00_evBoxOk 8 ⟨8181, 8245, 512, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_208 :
    b6r4cz_00_evBoxOk 8 ⟨8245, 8309, 512, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_209 :
    b6r4cz_00_evBoxOk 8 ⟨8309, 8437, 512, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_210 :
    b6r4cz_00_evBoxOk 8 ⟨8437, 8565, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_211 :
    b6r4cz_00_evBoxOk 8 ⟨8565, 8693, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_212 :
    b6r4cz_00_evBoxOk 8 ⟨8693, 8821, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_213 :
    b6r4cz_00_evBoxOk 8 ⟨8821, 8949, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_214 :
    b6r4cz_00_evBoxOk 8 ⟨8949, 9077, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_215 :
    b6r4cz_00_evBoxOk 8 ⟨9077, 9205, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_216 :
    b6r4cz_00_evBoxOk 8 ⟨9205, 9333, 512, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_217 :
    b6r4cz_00_evBoxOk 8 ⟨9333, 9461, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_218 :
    b6r4cz_00_evBoxOk 8 ⟨9461, 9589, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_219 :
    b6r4cz_00_evBoxOk 8 ⟨9589, 9717, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_220 :
    b6r4cz_00_evBoxOk 8 ⟨9717, 9845, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_221 :
    b6r4cz_00_evBoxOk 8 ⟨9845, 9973, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_222 :
    b6r4cz_00_evBoxOk 8 ⟨9973, 10101, 512, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_223 :
    b6r4cz_00_evBoxOk 8 ⟨10101, 10229, 512, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_224 :
    b6r4cz_00_evBoxOk 8 ⟨10229, 10357, 512, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_225 :
    b6r4cz_00_evBoxOk 8 ⟨10357, 10485, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_226 :
    b6r4cz_00_evBoxOk 8 ⟨10485, 10613, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_227 :
    b6r4cz_00_evBoxOk 8 ⟨10613, 10741, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_228 :
    b6r4cz_00_evBoxOk 8 ⟨10741, 10869, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_229 :
    b6r4cz_00_evBoxOk 8 ⟨10869, 10997, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_230 :
    b6r4cz_00_evBoxOk 8 ⟨10997, 11125, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_231 :
    b6r4cz_00_evBoxOk 8 ⟨11125, 11253, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_232 :
    b6r4cz_00_evBoxOk 8 ⟨11253, 11381, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_233 :
    b6r4cz_00_evBoxOk 8 ⟨11381, 11637, 512, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_234 :
    b6r4cz_00_evBoxOk 8 ⟨11637, 11893, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_235 :
    b6r4cz_00_evBoxOk 8 ⟨11893, 12149, 512, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_236 :
    b6r4cz_00_evBoxOk 8 ⟨12149, 12405, 512, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_237 :
    b6r4cz_00_evBoxOk 8 ⟨12405, 12661, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_238 :
    b6r4cz_00_evBoxOk 8 ⟨12661, 12917, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_239 :
    b6r4cz_00_evBoxOk 8 ⟨12917, 13173, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_240 :
    b6r4cz_00_evBoxOk 8 ⟨13173, 13429, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_241 :
    b6r4cz_00_evBoxOk 8 ⟨13429, 13685, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_242 :
    b6r4cz_00_evBoxOk 8 ⟨13685, 13941, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_243 :
    b6r4cz_00_evBoxOk 8 ⟨13941, 14197, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_244 :
    b6r4cz_00_evBoxOk 8 ⟨14197, 14453, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_245 :
    b6r4cz_00_evBoxOk 8 ⟨14453, 14709, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_246 :
    b6r4cz_00_evBoxOk 8 ⟨14709, 14965, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_247 :
    b6r4cz_00_evBoxOk 8 ⟨14965, 15221, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_248 :
    b6r4cz_00_evBoxOk 8 ⟨15221, 15477, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_249 :
    b6r4cz_00_evBoxOk 8 ⟨15477, 15733, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_250 :
    b6r4cz_00_evBoxOk 8 ⟨15733, 15989, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_251 :
    b6r4cz_00_evBoxOk 8 ⟨15989, 16245, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_252 :
    b6r4cz_00_evBoxOk 8 ⟨16245, 16757, 512, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_253 :
    b6r4cz_00_evBoxOk 8 ⟨16757, 17269, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_254 :
    b6r4cz_00_evBoxOk 8 ⟨17269, 17781, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_255 :
    b6r4cz_00_evBoxOk 8 ⟨17781, 18293, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_256 :
    b6r4cz_00_evBoxOk 8 ⟨18293, 18805, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_257 :
    b6r4cz_00_evBoxOk 8 ⟨18805, 19317, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_258 :
    b6r4cz_00_evBoxOk 8 ⟨19317, 19829, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_259 :
    b6r4cz_00_evBoxOk 8 ⟨19829, 20341, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_260 :
    b6r4cz_00_evBoxOk 8 ⟨20341, 20853, 512, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_261 :
    b6r4cz_00_evBoxOk 8 ⟨20853, 21365, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_262 :
    b6r4cz_00_evBoxOk 8 ⟨21365, 21877, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_263 :
    b6r4cz_00_evBoxOk 8 ⟨21877, 22389, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_264 :
    b6r4cz_00_evBoxOk 8 ⟨22389, 22901, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_265 :
    b6r4cz_00_evBoxOk 8 ⟨22901, 23413, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_266 :
    b6r4cz_00_evBoxOk 8 ⟨23413, 23925, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_267 :
    b6r4cz_00_evBoxOk 8 ⟨23925, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      8 48 1
      5045 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      8 48 1
      9 1 (b6r4cz_00_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_59 <|
  hr
private theorem b6r4cz_00_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      8 48 1
      5649 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      8 48 1
      5045 512 (b6r4cz_00_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_119 <|
  hr
private theorem b6r4cz_00_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      8 48 1
      6453 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      8 48 1
      5649 512 (b6r4cz_00_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_179 <|
  hr
private theorem b6r4cz_00_ev8_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      8 48 1
      13173 512 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      8 48 1
      6453 512 (b6r4cz_00_ev8_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_239 <|
  hr
private theorem b6r4cz_00_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      8 48 1
      13173 512 b6r4cz_00_ev8_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev8_267 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r4cz_00_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      8 48 1
      9 1 b6r4cz_00_ev8_boxes = true :=
  b6r4cz_00_ev8_ok_s0 <|
  b6r4cz_00_ev8_ok_s1 <|
  b6r4cz_00_ev8_ok_s2 <|
  b6r4cz_00_ev8_ok_s3 <|
  b6r4cz_00_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
