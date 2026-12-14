/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A01Core

/-!
# Mixed Even Chunk 2 for `[0.517,0.51735]x[1.39825,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6r3a_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_01_ev4_0 :
    b6r3a_01_evBoxOk 4 ⟨2560, 2561, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_1 :
    b6r3a_01_evBoxOk 4 ⟨2561, 2562, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_2 :
    b6r3a_01_evBoxOk 4 ⟨2562, 2563, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_3 :
    b6r3a_01_evBoxOk 4 ⟨2563, 2565, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_4 :
    b6r3a_01_evBoxOk 4 ⟨2565, 2567, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_5 :
    b6r3a_01_evBoxOk 4 ⟨2567, 2568, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_6 :
    b6r3a_01_evBoxOk 4 ⟨2568, 2569, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_7 :
    b6r3a_01_evBoxOk 4 ⟨2569, 2570, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_8 :
    b6r3a_01_evBoxOk 4 ⟨2570, 2571, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_9 :
    b6r3a_01_evBoxOk 4 ⟨2571, 2572, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_10 :
    b6r3a_01_evBoxOk 4 ⟨2572, 2573, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_11 :
    b6r3a_01_evBoxOk 4 ⟨2573, 2574, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_12 :
    b6r3a_01_evBoxOk 4 ⟨2574, 2575, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_13 :
    b6r3a_01_evBoxOk 4 ⟨2575, 2576, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_14 :
    b6r3a_01_evBoxOk 4 ⟨5152, 5153, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_15 :
    b6r3a_01_evBoxOk 4 ⟨5153, 5154, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_16 :
    b6r3a_01_evBoxOk 4 ⟨5154, 5155, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_17 :
    b6r3a_01_evBoxOk 4 ⟨5155, 5156, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_18 :
    b6r3a_01_evBoxOk 4 ⟨5156, 5157, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_19 :
    b6r3a_01_evBoxOk 4 ⟨5157, 5158, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_20 :
    b6r3a_01_evBoxOk 4 ⟨5158, 5159, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_21 :
    b6r3a_01_evBoxOk 4 ⟨5159, 5160, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_22 :
    b6r3a_01_evBoxOk 4 ⟨5160, 5161, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_23 :
    b6r3a_01_evBoxOk 4 ⟨5161, 5163, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_24 :
    b6r3a_01_evBoxOk 4 ⟨5163, 5165, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_25 :
    b6r3a_01_evBoxOk 4 ⟨5165, 5167, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_26 :
    b6r3a_01_evBoxOk 4 ⟨5167, 5169, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_27 :
    b6r3a_01_evBoxOk 4 ⟨5169, 5173, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_28 :
    b6r3a_01_evBoxOk 4 ⟨5173, 5177, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_29 :
    b6r3a_01_evBoxOk 4 ⟨5177, 5181, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_30 :
    b6r3a_01_evBoxOk 4 ⟨5181, 5185, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_31 :
    b6r3a_01_evBoxOk 4 ⟨5185, 5189, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_32 :
    b6r3a_01_evBoxOk 4 ⟨5189, 5193, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_33 :
    b6r3a_01_evBoxOk 4 ⟨5193, 5201, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_34 :
    b6r3a_01_evBoxOk 4 ⟨5201, 5209, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_35 :
    b6r3a_01_evBoxOk 4 ⟨5209, 5217, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_36 :
    b6r3a_01_evBoxOk 4 ⟨5217, 5225, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_37 :
    b6r3a_01_evBoxOk 4 ⟨5225, 5233, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_38 :
    b6r3a_01_evBoxOk 4 ⟨5233, 5241, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_39 :
    b6r3a_01_evBoxOk 4 ⟨5241, 5249, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_40 :
    b6r3a_01_evBoxOk 4 ⟨5249, 5265, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_41 :
    b6r3a_01_evBoxOk 4 ⟨5265, 5281, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_42 :
    b6r3a_01_evBoxOk 4 ⟨5281, 5297, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_43 :
    b6r3a_01_evBoxOk 4 ⟨5297, 5313, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_44 :
    b6r3a_01_evBoxOk 4 ⟨5313, 5329, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_45 :
    b6r3a_01_evBoxOk 4 ⟨5329, 5345, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_46 :
    b6r3a_01_evBoxOk 4 ⟨5345, 5361, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_47 :
    b6r3a_01_evBoxOk 4 ⟨5361, 5377, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_48 :
    b6r3a_01_evBoxOk 4 ⟨5377, 5393, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_49 :
    b6r3a_01_evBoxOk 4 ⟨5393, 5409, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_50 :
    b6r3a_01_evBoxOk 4 ⟨5409, 5425, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_51 :
    b6r3a_01_evBoxOk 4 ⟨5425, 5441, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_52 :
    b6r3a_01_evBoxOk 4 ⟨5441, 5457, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_53 :
    b6r3a_01_evBoxOk 4 ⟨5457, 5465, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_54 :
    b6r3a_01_evBoxOk 4 ⟨5465, 5473, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_55 :
    b6r3a_01_evBoxOk 4 ⟨5473, 5481, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_56 :
    b6r3a_01_evBoxOk 4 ⟨5481, 5489, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_57 :
    b6r3a_01_evBoxOk 4 ⟨5489, 5497, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_58 :
    b6r3a_01_evBoxOk 4 ⟨5497, 5505, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_59 :
    b6r3a_01_evBoxOk 4 ⟨5505, 5513, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_60 :
    b6r3a_01_evBoxOk 4 ⟨5513, 5521, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_61 :
    b6r3a_01_evBoxOk 4 ⟨5521, 5529, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_62 :
    b6r3a_01_evBoxOk 4 ⟨5529, 5537, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_63 :
    b6r3a_01_evBoxOk 4 ⟨5537, 5545, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_64 :
    b6r3a_01_evBoxOk 4 ⟨5545, 5553, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_65 :
    b6r3a_01_evBoxOk 4 ⟨5553, 5561, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_66 :
    b6r3a_01_evBoxOk 4 ⟨5561, 5569, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_67 :
    b6r3a_01_evBoxOk 4 ⟨5569, 5573, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_68 :
    b6r3a_01_evBoxOk 4 ⟨5573, 5577, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_69 :
    b6r3a_01_evBoxOk 4 ⟨5577, 5581, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_70 :
    b6r3a_01_evBoxOk 4 ⟨5581, 5585, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_71 :
    b6r3a_01_evBoxOk 4 ⟨5585, 5589, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_72 :
    b6r3a_01_evBoxOk 4 ⟨5589, 5593, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_73 :
    b6r3a_01_evBoxOk 4 ⟨5593, 5597, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_74 :
    b6r3a_01_evBoxOk 4 ⟨5597, 5601, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_75 :
    b6r3a_01_evBoxOk 4 ⟨5601, 5605, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_76 :
    b6r3a_01_evBoxOk 4 ⟨5605, 5609, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_77 :
    b6r3a_01_evBoxOk 4 ⟨5609, 5613, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_78 :
    b6r3a_01_evBoxOk 4 ⟨5613, 5617, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_79 :
    b6r3a_01_evBoxOk 4 ⟨5617, 5621, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_80 :
    b6r3a_01_evBoxOk 4 ⟨5621, 5625, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_81 :
    b6r3a_01_evBoxOk 4 ⟨5625, 5629, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_82 :
    b6r3a_01_evBoxOk 4 ⟨5629, 5633, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_83 :
    b6r3a_01_evBoxOk 4 ⟨5633, 5637, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_84 :
    b6r3a_01_evBoxOk 4 ⟨5637, 5641, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_85 :
    b6r3a_01_evBoxOk 4 ⟨5641, 5649, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_86 :
    b6r3a_01_evBoxOk 4 ⟨5649, 5657, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_87 :
    b6r3a_01_evBoxOk 4 ⟨5657, 5665, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_88 :
    b6r3a_01_evBoxOk 4 ⟨5665, 5673, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_89 :
    b6r3a_01_evBoxOk 4 ⟨5673, 5681, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_90 :
    b6r3a_01_evBoxOk 4 ⟨5681, 5689, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_91 :
    b6r3a_01_evBoxOk 4 ⟨5689, 5697, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_92 :
    b6r3a_01_evBoxOk 4 ⟨5697, 5705, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_93 :
    b6r3a_01_evBoxOk 4 ⟨5705, 5713, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_94 :
    b6r3a_01_evBoxOk 4 ⟨5713, 5721, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_95 :
    b6r3a_01_evBoxOk 4 ⟨5721, 5729, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_96 :
    b6r3a_01_evBoxOk 4 ⟨5729, 5737, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_97 :
    b6r3a_01_evBoxOk 4 ⟨5737, 5745, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_98 :
    b6r3a_01_evBoxOk 4 ⟨5745, 5753, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_99 :
    b6r3a_01_evBoxOk 4 ⟨5753, 5769, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_100 :
    b6r3a_01_evBoxOk 4 ⟨5769, 5785, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_101 :
    b6r3a_01_evBoxOk 4 ⟨5785, 5801, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_102 :
    b6r3a_01_evBoxOk 4 ⟨5801, 5817, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_103 :
    b6r3a_01_evBoxOk 4 ⟨5817, 5833, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_104 :
    b6r3a_01_evBoxOk 4 ⟨5833, 5849, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_105 :
    b6r3a_01_evBoxOk 4 ⟨5849, 5865, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_106 :
    b6r3a_01_evBoxOk 4 ⟨5865, 5881, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_107 :
    b6r3a_01_evBoxOk 4 ⟨5881, 5897, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_108 :
    b6r3a_01_evBoxOk 4 ⟨5897, 5913, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_109 :
    b6r3a_01_evBoxOk 4 ⟨5913, 5929, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_110 :
    b6r3a_01_evBoxOk 4 ⟨5929, 5945, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_111 :
    b6r3a_01_evBoxOk 4 ⟨5945, 5961, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_112 :
    b6r3a_01_evBoxOk 4 ⟨5961, 5977, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_113 :
    b6r3a_01_evBoxOk 4 ⟨5977, 5993, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_114 :
    b6r3a_01_evBoxOk 4 ⟨5993, 6009, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_115 :
    b6r3a_01_evBoxOk 4 ⟨6009, 6025, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_116 :
    b6r3a_01_evBoxOk 4 ⟨6025, 6041, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_117 :
    b6r3a_01_evBoxOk 4 ⟨6041, 6057, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_118 :
    b6r3a_01_evBoxOk 4 ⟨6057, 6073, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_119 :
    b6r3a_01_evBoxOk 4 ⟨6073, 6089, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_120 :
    b6r3a_01_evBoxOk 4 ⟨6089, 6105, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_121 :
    b6r3a_01_evBoxOk 4 ⟨6105, 6121, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_122 :
    b6r3a_01_evBoxOk 4 ⟨6121, 6153, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_123 :
    b6r3a_01_evBoxOk 4 ⟨6153, 6185, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_124 :
    b6r3a_01_evBoxOk 4 ⟨6185, 6217, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_125 :
    b6r3a_01_evBoxOk 4 ⟨6217, 6249, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_126 :
    b6r3a_01_evBoxOk 4 ⟨6249, 6281, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_127 :
    b6r3a_01_evBoxOk 4 ⟨6281, 6313, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_128 :
    b6r3a_01_evBoxOk 4 ⟨6313, 6345, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_129 :
    b6r3a_01_evBoxOk 4 ⟨6345, 6377, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_130 :
    b6r3a_01_evBoxOk 4 ⟨6377, 6409, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_131 :
    b6r3a_01_evBoxOk 4 ⟨6409, 6441, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_132 :
    b6r3a_01_evBoxOk 4 ⟨6441, 6473, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_133 :
    b6r3a_01_evBoxOk 4 ⟨6473, 6505, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_134 :
    b6r3a_01_evBoxOk 4 ⟨6505, 6537, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_135 :
    b6r3a_01_evBoxOk 4 ⟨6537, 6569, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_136 :
    b6r3a_01_evBoxOk 4 ⟨6569, 6601, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_137 :
    b6r3a_01_evBoxOk 4 ⟨6601, 6633, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_138 :
    b6r3a_01_evBoxOk 4 ⟨6633, 6665, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_139 :
    b6r3a_01_evBoxOk 4 ⟨6665, 6697, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_140 :
    b6r3a_01_evBoxOk 4 ⟨6697, 6729, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_141 :
    b6r3a_01_evBoxOk 4 ⟨6729, 6761, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_142 :
    b6r3a_01_evBoxOk 4 ⟨6761, 6793, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_143 :
    b6r3a_01_evBoxOk 4 ⟨6793, 6825, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_144 :
    b6r3a_01_evBoxOk 4 ⟨6825, 6857, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_145 :
    b6r3a_01_evBoxOk 4 ⟨6857, 6889, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_146 :
    b6r3a_01_evBoxOk 4 ⟨6889, 6921, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_147 :
    b6r3a_01_evBoxOk 4 ⟨6921, 6953, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_148 :
    b6r3a_01_evBoxOk 4 ⟨6953, 6985, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_149 :
    b6r3a_01_evBoxOk 4 ⟨6985, 7017, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_150 :
    b6r3a_01_evBoxOk 4 ⟨7017, 7049, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_151 :
    b6r3a_01_evBoxOk 4 ⟨7049, 7081, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_152 :
    b6r3a_01_evBoxOk 4 ⟨7081, 7113, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_153 :
    b6r3a_01_evBoxOk 4 ⟨7113, 7129, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_154 :
    b6r3a_01_evBoxOk 4 ⟨7129, 7145, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_155 :
    b6r3a_01_evBoxOk 4 ⟨7145, 7161, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_156 :
    b6r3a_01_evBoxOk 4 ⟨7161, 7177, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_157 :
    b6r3a_01_evBoxOk 4 ⟨7177, 7193, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_158 :
    b6r3a_01_evBoxOk 4 ⟨7193, 7209, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_159 :
    b6r3a_01_evBoxOk 4 ⟨7209, 7225, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_160 :
    b6r3a_01_evBoxOk 4 ⟨7225, 7241, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_161 :
    b6r3a_01_evBoxOk 4 ⟨7241, 7257, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_162 :
    b6r3a_01_evBoxOk 4 ⟨7257, 7273, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_163 :
    b6r3a_01_evBoxOk 4 ⟨7273, 7289, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_164 :
    b6r3a_01_evBoxOk 4 ⟨7289, 7305, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_165 :
    b6r3a_01_evBoxOk 4 ⟨7305, 7321, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_166 :
    b6r3a_01_evBoxOk 4 ⟨7321, 7337, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_167 :
    b6r3a_01_evBoxOk 4 ⟨7337, 7353, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_168 :
    b6r3a_01_evBoxOk 4 ⟨7353, 7369, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_169 :
    b6r3a_01_evBoxOk 4 ⟨7369, 7385, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_170 :
    b6r3a_01_evBoxOk 4 ⟨7385, 7401, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_171 :
    b6r3a_01_evBoxOk 4 ⟨7401, 7417, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_172 :
    b6r3a_01_evBoxOk 4 ⟨7417, 7433, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_173 :
    b6r3a_01_evBoxOk 4 ⟨7433, 7441, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_174 :
    b6r3a_01_evBoxOk 4 ⟨7441, 7449, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_175 :
    b6r3a_01_evBoxOk 4 ⟨7449, 7457, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_176 :
    b6r3a_01_evBoxOk 4 ⟨7457, 7465, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_177 :
    b6r3a_01_evBoxOk 4 ⟨7465, 7473, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_178 :
    b6r3a_01_evBoxOk 4 ⟨7473, 7481, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_179 :
    b6r3a_01_evBoxOk 4 ⟨7481, 7489, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_180 :
    b6r3a_01_evBoxOk 4 ⟨7489, 7497, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_181 :
    b6r3a_01_evBoxOk 4 ⟨7497, 7505, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_182 :
    b6r3a_01_evBoxOk 4 ⟨7505, 7513, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_183 :
    b6r3a_01_evBoxOk 4 ⟨7513, 7521, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_184 :
    b6r3a_01_evBoxOk 4 ⟨7521, 7529, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_185 :
    b6r3a_01_evBoxOk 4 ⟨7529, 7537, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_186 :
    b6r3a_01_evBoxOk 4 ⟨7537, 7545, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_187 :
    b6r3a_01_evBoxOk 4 ⟨7545, 7553, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_188 :
    b6r3a_01_evBoxOk 4 ⟨7553, 7561, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_189 :
    b6r3a_01_evBoxOk 4 ⟨7561, 7569, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_190 :
    b6r3a_01_evBoxOk 4 ⟨7569, 7577, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_191 :
    b6r3a_01_evBoxOk 4 ⟨7577, 7585, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_192 :
    b6r3a_01_evBoxOk 4 ⟨7585, 7593, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_193 :
    b6r3a_01_evBoxOk 4 ⟨7593, 7601, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_194 :
    b6r3a_01_evBoxOk 4 ⟨7601, 7609, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_195 :
    b6r3a_01_evBoxOk 4 ⟨7609, 7617, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_196 :
    b6r3a_01_evBoxOk 4 ⟨7617, 7625, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_197 :
    b6r3a_01_evBoxOk 4 ⟨7625, 7633, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_198 :
    b6r3a_01_evBoxOk 4 ⟨7633, 7641, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_199 :
    b6r3a_01_evBoxOk 4 ⟨7641, 7649, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_200 :
    b6r3a_01_evBoxOk 4 ⟨7649, 7657, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_201 :
    b6r3a_01_evBoxOk 4 ⟨7657, 7665, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_202 :
    b6r3a_01_evBoxOk 4 ⟨7665, 7673, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_203 :
    b6r3a_01_evBoxOk 4 ⟨7673, 7681, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_204 :
    b6r3a_01_evBoxOk 4 ⟨7681, 7689, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_205 :
    b6r3a_01_evBoxOk 4 ⟨7689, 7697, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_206 :
    b6r3a_01_evBoxOk 4 ⟨7697, 7705, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_207 :
    b6r3a_01_evBoxOk 4 ⟨7705, 7713, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_208 :
    b6r3a_01_evBoxOk 4 ⟨7713, 7721, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_209 :
    b6r3a_01_evBoxOk 4 ⟨7721, 7729, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_210 :
    b6r3a_01_evBoxOk 4 ⟨7729, 7737, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_211 :
    b6r3a_01_evBoxOk 4 ⟨7737, 7745, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_212 :
    b6r3a_01_evBoxOk 4 ⟨7745, 7753, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_213 :
    b6r3a_01_evBoxOk 4 ⟨7753, 7761, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_214 :
    b6r3a_01_evBoxOk 4 ⟨7761, 7769, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_215 :
    b6r3a_01_evBoxOk 4 ⟨7769, 7777, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_216 :
    b6r3a_01_evBoxOk 4 ⟨7777, 7785, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_217 :
    b6r3a_01_evBoxOk 4 ⟨7785, 7793, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_218 :
    b6r3a_01_evBoxOk 4 ⟨7793, 7801, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_219 :
    b6r3a_01_evBoxOk 4 ⟨7801, 7809, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_220 :
    b6r3a_01_evBoxOk 4 ⟨7809, 7817, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_221 :
    b6r3a_01_evBoxOk 4 ⟨7817, 7825, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_222 :
    b6r3a_01_evBoxOk 4 ⟨7825, 7833, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_223 :
    b6r3a_01_evBoxOk 4 ⟨7833, 7841, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_224 :
    b6r3a_01_evBoxOk 4 ⟨7841, 7849, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_225 :
    b6r3a_01_evBoxOk 4 ⟨7849, 7857, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_226 :
    b6r3a_01_evBoxOk 4 ⟨7857, 7865, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_227 :
    b6r3a_01_evBoxOk 4 ⟨7865, 7873, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_228 :
    b6r3a_01_evBoxOk 4 ⟨7873, 7881, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_229 :
    b6r3a_01_evBoxOk 4 ⟨7881, 7889, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_230 :
    b6r3a_01_evBoxOk 4 ⟨7889, 7897, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_231 :
    b6r3a_01_evBoxOk 4 ⟨7897, 7905, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_232 :
    b6r3a_01_evBoxOk 4 ⟨7905, 7913, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_233 :
    b6r3a_01_evBoxOk 4 ⟨7913, 7921, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_234 :
    b6r3a_01_evBoxOk 4 ⟨7921, 7929, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_235 :
    b6r3a_01_evBoxOk 4 ⟨7929, 7937, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_236 :
    b6r3a_01_evBoxOk 4 ⟨7937, 7945, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_237 :
    b6r3a_01_evBoxOk 4 ⟨7945, 7953, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_238 :
    b6r3a_01_evBoxOk 4 ⟨7953, 7961, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_239 :
    b6r3a_01_evBoxOk 4 ⟨7961, 7969, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_240 :
    b6r3a_01_evBoxOk 4 ⟨7969, 7977, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_241 :
    b6r3a_01_evBoxOk 4 ⟨7977, 7985, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_242 :
    b6r3a_01_evBoxOk 4 ⟨7985, 7993, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_243 :
    b6r3a_01_evBoxOk 4 ⟨7993, 8001, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_244 :
    b6r3a_01_evBoxOk 4 ⟨8001, 8009, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_245 :
    b6r3a_01_evBoxOk 4 ⟨8009, 8017, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_246 :
    b6r3a_01_evBoxOk 4 ⟨8017, 8025, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_247 :
    b6r3a_01_evBoxOk 4 ⟨8025, 8033, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_248 :
    b6r3a_01_evBoxOk 4 ⟨8033, 8041, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_249 :
    b6r3a_01_evBoxOk 4 ⟨8041, 8049, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_250 :
    b6r3a_01_evBoxOk 4 ⟨8049, 8057, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_251 :
    b6r3a_01_evBoxOk 4 ⟨8057, 8065, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_252 :
    b6r3a_01_evBoxOk 4 ⟨8065, 8073, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_253 :
    b6r3a_01_evBoxOk 4 ⟨8073, 8081, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_254 :
    b6r3a_01_evBoxOk 4 ⟨8081, 8089, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_255 :
    b6r3a_01_evBoxOk 4 ⟨8089, 8097, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_256 :
    b6r3a_01_evBoxOk 4 ⟨8097, 8105, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_257 :
    b6r3a_01_evBoxOk 4 ⟨8105, 8113, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_258 :
    b6r3a_01_evBoxOk 4 ⟨8113, 8121, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_259 :
    b6r3a_01_evBoxOk 4 ⟨8121, 8129, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_260 :
    b6r3a_01_evBoxOk 4 ⟨8129, 8137, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_261 :
    b6r3a_01_evBoxOk 4 ⟨8137, 8145, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_262 :
    b6r3a_01_evBoxOk 4 ⟨8145, 8153, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_263 :
    b6r3a_01_evBoxOk 4 ⟨8153, 8161, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_264 :
    b6r3a_01_evBoxOk 4 ⟨8161, 8169, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_265 :
    b6r3a_01_evBoxOk 4 ⟨8169, 8177, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_266 :
    b6r3a_01_evBoxOk 4 ⟨8177, 8185, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_267 :
    b6r3a_01_evBoxOk 4 ⟨8185, 8193, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_268 :
    b6r3a_01_evBoxOk 4 ⟨8193, 8201, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_269 :
    b6r3a_01_evBoxOk 4 ⟨8201, 8209, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_270 :
    b6r3a_01_evBoxOk 4 ⟨8209, 8217, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_271 :
    b6r3a_01_evBoxOk 4 ⟨8217, 8225, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_272 :
    b6r3a_01_evBoxOk 4 ⟨8225, 8233, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_273 :
    b6r3a_01_evBoxOk 4 ⟨8233, 8241, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_274 :
    b6r3a_01_evBoxOk 4 ⟨8241, 8249, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_275 :
    b6r3a_01_evBoxOk 4 ⟨8249, 8257, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_276 :
    b6r3a_01_evBoxOk 4 ⟨8257, 8265, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_277 :
    b6r3a_01_evBoxOk 4 ⟨8265, 8273, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_278 :
    b6r3a_01_evBoxOk 4 ⟨8273, 8281, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_279 :
    b6r3a_01_evBoxOk 4 ⟨8281, 8289, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_280 :
    b6r3a_01_evBoxOk 4 ⟨8289, 8297, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_281 :
    b6r3a_01_evBoxOk 4 ⟨8297, 8305, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_282 :
    b6r3a_01_evBoxOk 4 ⟨8305, 8313, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_283 :
    b6r3a_01_evBoxOk 4 ⟨8313, 8321, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_284 :
    b6r3a_01_evBoxOk 4 ⟨8321, 8329, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_285 :
    b6r3a_01_evBoxOk 4 ⟨8329, 8337, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_286 :
    b6r3a_01_evBoxOk 4 ⟨8337, 8345, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_287 :
    b6r3a_01_evBoxOk 4 ⟨8345, 8353, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_288 :
    b6r3a_01_evBoxOk 4 ⟨8353, 8361, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_289 :
    b6r3a_01_evBoxOk 4 ⟨8361, 8369, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_290 :
    b6r3a_01_evBoxOk 4 ⟨8369, 8377, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_291 :
    b6r3a_01_evBoxOk 4 ⟨8377, 8385, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_292 :
    b6r3a_01_evBoxOk 4 ⟨8385, 8393, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_293 :
    b6r3a_01_evBoxOk 4 ⟨8393, 8401, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_294 :
    b6r3a_01_evBoxOk 4 ⟨8401, 8409, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_295 :
    b6r3a_01_evBoxOk 4 ⟨8409, 8417, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_296 :
    b6r3a_01_evBoxOk 4 ⟨8417, 8425, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_297 :
    b6r3a_01_evBoxOk 4 ⟨8425, 8433, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_298 :
    b6r3a_01_evBoxOk 4 ⟨8433, 8441, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_299 :
    b6r3a_01_evBoxOk 4 ⟨8441, 8449, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_300 :
    b6r3a_01_evBoxOk 4 ⟨8449, 8457, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_301 :
    b6r3a_01_evBoxOk 4 ⟨8457, 8465, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_302 :
    b6r3a_01_evBoxOk 4 ⟨8465, 8473, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_303 :
    b6r3a_01_evBoxOk 4 ⟨8473, 8481, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_304 :
    b6r3a_01_evBoxOk 4 ⟨8481, 8489, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_305 :
    b6r3a_01_evBoxOk 4 ⟨8489, 8497, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_306 :
    b6r3a_01_evBoxOk 4 ⟨8497, 8505, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_307 :
    b6r3a_01_evBoxOk 4 ⟨8505, 8513, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_308 :
    b6r3a_01_evBoxOk 4 ⟨8513, 8521, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_309 :
    b6r3a_01_evBoxOk 4 ⟨8521, 8529, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_310 :
    b6r3a_01_evBoxOk 4 ⟨8529, 8537, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_311 :
    b6r3a_01_evBoxOk 4 ⟨8537, 8545, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_312 :
    b6r3a_01_evBoxOk 4 ⟨8545, 8553, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_313 :
    b6r3a_01_evBoxOk 4 ⟨8553, 8561, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_314 :
    b6r3a_01_evBoxOk 4 ⟨8561, 8569, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_315 :
    b6r3a_01_evBoxOk 4 ⟨8569, 8577, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_316 :
    b6r3a_01_evBoxOk 4 ⟨8577, 8585, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_317 :
    b6r3a_01_evBoxOk 4 ⟨8585, 8593, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_318 :
    b6r3a_01_evBoxOk 4 ⟨8593, 8601, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_319 :
    b6r3a_01_evBoxOk 4 ⟨8601, 8609, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_320 :
    b6r3a_01_evBoxOk 4 ⟨8609, 8617, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_321 :
    b6r3a_01_evBoxOk 4 ⟨8617, 8625, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_322 :
    b6r3a_01_evBoxOk 4 ⟨8625, 8633, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_323 :
    b6r3a_01_evBoxOk 4 ⟨8633, 8649, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_324 :
    b6r3a_01_evBoxOk 4 ⟨8649, 8665, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_325 :
    b6r3a_01_evBoxOk 4 ⟨8665, 8681, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_326 :
    b6r3a_01_evBoxOk 4 ⟨8681, 8697, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_327 :
    b6r3a_01_evBoxOk 4 ⟨8697, 8713, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_328 :
    b6r3a_01_evBoxOk 4 ⟨8713, 8729, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_329 :
    b6r3a_01_evBoxOk 4 ⟨8729, 8745, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_330 :
    b6r3a_01_evBoxOk 4 ⟨8745, 8761, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_331 :
    b6r3a_01_evBoxOk 4 ⟨8761, 8777, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_332 :
    b6r3a_01_evBoxOk 4 ⟨8777, 8793, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_333 :
    b6r3a_01_evBoxOk 4 ⟨8793, 8809, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_334 :
    b6r3a_01_evBoxOk 4 ⟨8809, 8825, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_335 :
    b6r3a_01_evBoxOk 4 ⟨8825, 8841, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_336 :
    b6r3a_01_evBoxOk 4 ⟨8841, 8857, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_337 :
    b6r3a_01_evBoxOk 4 ⟨8857, 8873, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_338 :
    b6r3a_01_evBoxOk 4 ⟨8873, 8889, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_339 :
    b6r3a_01_evBoxOk 4 ⟨8889, 8905, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_340 :
    b6r3a_01_evBoxOk 4 ⟨8905, 8921, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_341 :
    b6r3a_01_evBoxOk 4 ⟨8921, 8937, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_342 :
    b6r3a_01_evBoxOk 4 ⟨8937, 8953, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_343 :
    b6r3a_01_evBoxOk 4 ⟨8953, 8969, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_344 :
    b6r3a_01_evBoxOk 4 ⟨8969, 8985, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_345 :
    b6r3a_01_evBoxOk 4 ⟨8985, 9001, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_346 :
    b6r3a_01_evBoxOk 4 ⟨9001, 9017, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_347 :
    b6r3a_01_evBoxOk 4 ⟨9017, 9033, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_348 :
    b6r3a_01_evBoxOk 4 ⟨9033, 9049, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_349 :
    b6r3a_01_evBoxOk 4 ⟨9049, 9065, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_350 :
    b6r3a_01_evBoxOk 4 ⟨9065, 9081, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_351 :
    b6r3a_01_evBoxOk 4 ⟨9081, 9097, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_352 :
    b6r3a_01_evBoxOk 4 ⟨9097, 9113, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_353 :
    b6r3a_01_evBoxOk 4 ⟨9113, 9129, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_354 :
    b6r3a_01_evBoxOk 4 ⟨9129, 9145, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_355 :
    b6r3a_01_evBoxOk 4 ⟨9145, 9161, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_356 :
    b6r3a_01_evBoxOk 4 ⟨9161, 9177, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_357 :
    b6r3a_01_evBoxOk 4 ⟨9177, 9193, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_358 :
    b6r3a_01_evBoxOk 4 ⟨9193, 9209, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_359 :
    b6r3a_01_evBoxOk 4 ⟨9209, 9225, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_360 :
    b6r3a_01_evBoxOk 4 ⟨9225, 9241, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_361 :
    b6r3a_01_evBoxOk 4 ⟨9241, 9257, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_362 :
    b6r3a_01_evBoxOk 4 ⟨9257, 9273, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_363 :
    b6r3a_01_evBoxOk 4 ⟨9273, 9289, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_364 :
    b6r3a_01_evBoxOk 4 ⟨9289, 9305, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_365 :
    b6r3a_01_evBoxOk 4 ⟨9305, 9321, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_366 :
    b6r3a_01_evBoxOk 4 ⟨9321, 9337, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_367 :
    b6r3a_01_evBoxOk 4 ⟨9337, 9353, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_368 :
    b6r3a_01_evBoxOk 4 ⟨9353, 9369, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_369 :
    b6r3a_01_evBoxOk 4 ⟨9369, 9385, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_370 :
    b6r3a_01_evBoxOk 4 ⟨9385, 9401, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_371 :
    b6r3a_01_evBoxOk 4 ⟨9401, 9417, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_372 :
    b6r3a_01_evBoxOk 4 ⟨9417, 9433, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_373 :
    b6r3a_01_evBoxOk 4 ⟨9433, 9449, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_374 :
    b6r3a_01_evBoxOk 4 ⟨9449, 9465, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_375 :
    b6r3a_01_evBoxOk 4 ⟨9465, 9481, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_376 :
    b6r3a_01_evBoxOk 4 ⟨9481, 9497, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_377 :
    b6r3a_01_evBoxOk 4 ⟨9497, 9513, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_378 :
    b6r3a_01_evBoxOk 4 ⟨9513, 9529, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_379 :
    b6r3a_01_evBoxOk 4 ⟨9529, 9545, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_380 :
    b6r3a_01_evBoxOk 4 ⟨9545, 9561, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_381 :
    b6r3a_01_evBoxOk 4 ⟨9561, 9577, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_382 :
    b6r3a_01_evBoxOk 4 ⟨9577, 9593, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_383 :
    b6r3a_01_evBoxOk 4 ⟨9593, 9609, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_384 :
    b6r3a_01_evBoxOk 4 ⟨9609, 9625, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_385 :
    b6r3a_01_evBoxOk 4 ⟨9625, 9641, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_386 :
    b6r3a_01_evBoxOk 4 ⟨9641, 9657, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_387 :
    b6r3a_01_evBoxOk 4 ⟨9657, 9673, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_388 :
    b6r3a_01_evBoxOk 4 ⟨9673, 9689, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_389 :
    b6r3a_01_evBoxOk 4 ⟨9689, 9705, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_390 :
    b6r3a_01_evBoxOk 4 ⟨9705, 9721, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_391 :
    b6r3a_01_evBoxOk 4 ⟨9721, 9737, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_392 :
    b6r3a_01_evBoxOk 4 ⟨9737, 9753, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_393 :
    b6r3a_01_evBoxOk 4 ⟨9753, 9769, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_394 :
    b6r3a_01_evBoxOk 4 ⟨9769, 9785, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_395 :
    b6r3a_01_evBoxOk 4 ⟨9785, 9801, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_396 :
    b6r3a_01_evBoxOk 4 ⟨9801, 9817, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_397 :
    b6r3a_01_evBoxOk 4 ⟨9817, 9833, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_398 :
    b6r3a_01_evBoxOk 4 ⟨9833, 9849, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_399 :
    b6r3a_01_evBoxOk 4 ⟨9849, 9865, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_400 :
    b6r3a_01_evBoxOk 4 ⟨9865, 9881, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_401 :
    b6r3a_01_evBoxOk 4 ⟨9881, 9897, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_402 :
    b6r3a_01_evBoxOk 4 ⟨9897, 9913, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_403 :
    b6r3a_01_evBoxOk 4 ⟨9913, 9929, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_404 :
    b6r3a_01_evBoxOk 4 ⟨9929, 9945, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_405 :
    b6r3a_01_evBoxOk 4 ⟨9945, 9961, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_406 :
    b6r3a_01_evBoxOk 4 ⟨9961, 9977, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_407 :
    b6r3a_01_evBoxOk 4 ⟨9977, 9993, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_408 :
    b6r3a_01_evBoxOk 4 ⟨9993, 10009, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_409 :
    b6r3a_01_evBoxOk 4 ⟨10009, 10025, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_410 :
    b6r3a_01_evBoxOk 4 ⟨10025, 10041, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_411 :
    b6r3a_01_evBoxOk 4 ⟨10041, 10057, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_412 :
    b6r3a_01_evBoxOk 4 ⟨10057, 10073, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_413 :
    b6r3a_01_evBoxOk 4 ⟨10073, 10089, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_414 :
    b6r3a_01_evBoxOk 4 ⟨10089, 10105, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_415 :
    b6r3a_01_evBoxOk 4 ⟨10105, 10121, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_416 :
    b6r3a_01_evBoxOk 4 ⟨10121, 10137, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_417 :
    b6r3a_01_evBoxOk 4 ⟨10137, 10153, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_418 :
    b6r3a_01_evBoxOk 4 ⟨10153, 10169, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_419 :
    b6r3a_01_evBoxOk 4 ⟨10169, 10185, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_420 :
    b6r3a_01_evBoxOk 4 ⟨10185, 10201, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_421 :
    b6r3a_01_evBoxOk 4 ⟨10201, 10217, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_422 :
    b6r3a_01_evBoxOk 4 ⟨10217, 10233, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_423 :
    b6r3a_01_evBoxOk 4 ⟨10233, 10249, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_424 :
    b6r3a_01_evBoxOk 4 ⟨10249, 10265, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_425 :
    b6r3a_01_evBoxOk 4 ⟨10265, 10281, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_426 :
    b6r3a_01_evBoxOk 4 ⟨10281, 10289, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_427 :
    b6r3a_01_evBoxOk 4 ⟨10289, 10297, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_428 :
    b6r3a_01_evBoxOk 4 ⟨10297, 10305, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_429 :
    b6r3a_01_evBoxOk 4 ⟨10305, 10313, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_430 :
    b6r3a_01_evBoxOk 4 ⟨10313, 10321, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_431 :
    b6r3a_01_evBoxOk 4 ⟨10321, 10329, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_432 :
    b6r3a_01_evBoxOk 4 ⟨10329, 10337, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_433 :
    b6r3a_01_evBoxOk 4 ⟨10337, 10345, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_434 :
    b6r3a_01_evBoxOk 4 ⟨10345, 10353, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_435 :
    b6r3a_01_evBoxOk 4 ⟨10353, 10361, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_436 :
    b6r3a_01_evBoxOk 4 ⟨10361, 10369, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_437 :
    b6r3a_01_evBoxOk 4 ⟨10369, 10377, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_438 :
    b6r3a_01_evBoxOk 4 ⟨10377, 10385, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_439 :
    b6r3a_01_evBoxOk 4 ⟨10385, 10393, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_440 :
    b6r3a_01_evBoxOk 4 ⟨10393, 10401, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_441 :
    b6r3a_01_evBoxOk 4 ⟨10401, 10409, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_442 :
    b6r3a_01_evBoxOk 4 ⟨10409, 10417, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_443 :
    b6r3a_01_evBoxOk 4 ⟨10417, 10425, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_444 :
    b6r3a_01_evBoxOk 4 ⟨10425, 10433, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_445 :
    b6r3a_01_evBoxOk 4 ⟨10433, 10441, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_446 :
    b6r3a_01_evBoxOk 4 ⟨10441, 10449, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_447 :
    b6r3a_01_evBoxOk 4 ⟨10449, 10457, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_448 :
    b6r3a_01_evBoxOk 4 ⟨10457, 10465, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_449 :
    b6r3a_01_evBoxOk 4 ⟨10465, 10473, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_450 :
    b6r3a_01_evBoxOk 4 ⟨10473, 10481, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_451 :
    b6r3a_01_evBoxOk 4 ⟨10481, 10489, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_452 :
    b6r3a_01_evBoxOk 4 ⟨10489, 10497, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_453 :
    b6r3a_01_evBoxOk 4 ⟨10497, 10505, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_454 :
    b6r3a_01_evBoxOk 4 ⟨10505, 10513, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_455 :
    b6r3a_01_evBoxOk 4 ⟨10513, 10521, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_456 :
    b6r3a_01_evBoxOk 4 ⟨10521, 10529, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_457 :
    b6r3a_01_evBoxOk 4 ⟨10529, 10537, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_458 :
    b6r3a_01_evBoxOk 4 ⟨10537, 10545, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_459 :
    b6r3a_01_evBoxOk 4 ⟨10545, 10553, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_460 :
    b6r3a_01_evBoxOk 4 ⟨10553, 10561, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_461 :
    b6r3a_01_evBoxOk 4 ⟨10561, 10569, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_462 :
    b6r3a_01_evBoxOk 4 ⟨10569, 10577, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_463 :
    b6r3a_01_evBoxOk 4 ⟨10577, 10585, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_464 :
    b6r3a_01_evBoxOk 4 ⟨10585, 10593, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_465 :
    b6r3a_01_evBoxOk 4 ⟨10593, 10601, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_466 :
    b6r3a_01_evBoxOk 4 ⟨10601, 10609, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_467 :
    b6r3a_01_evBoxOk 4 ⟨10609, 10617, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_468 :
    b6r3a_01_evBoxOk 4 ⟨10617, 10633, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_469 :
    b6r3a_01_evBoxOk 4 ⟨10633, 10649, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_470 :
    b6r3a_01_evBoxOk 4 ⟨10649, 10665, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_471 :
    b6r3a_01_evBoxOk 4 ⟨10665, 10681, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_472 :
    b6r3a_01_evBoxOk 4 ⟨10681, 10697, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_473 :
    b6r3a_01_evBoxOk 4 ⟨10697, 10713, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_474 :
    b6r3a_01_evBoxOk 4 ⟨10713, 10729, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_475 :
    b6r3a_01_evBoxOk 4 ⟨10729, 10745, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_476 :
    b6r3a_01_evBoxOk 4 ⟨10745, 10761, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_477 :
    b6r3a_01_evBoxOk 4 ⟨10761, 10777, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_478 :
    b6r3a_01_evBoxOk 4 ⟨10777, 10793, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_479 :
    b6r3a_01_evBoxOk 4 ⟨10793, 10809, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_480 :
    b6r3a_01_evBoxOk 4 ⟨10809, 10825, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_481 :
    b6r3a_01_evBoxOk 4 ⟨10825, 10841, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_482 :
    b6r3a_01_evBoxOk 4 ⟨10841, 10857, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_483 :
    b6r3a_01_evBoxOk 4 ⟨10857, 10873, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_484 :
    b6r3a_01_evBoxOk 4 ⟨10873, 10889, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_485 :
    b6r3a_01_evBoxOk 4 ⟨10889, 10905, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_486 :
    b6r3a_01_evBoxOk 4 ⟨10905, 10921, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_487 :
    b6r3a_01_evBoxOk 4 ⟨10921, 10937, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_488 :
    b6r3a_01_evBoxOk 4 ⟨10937, 10969, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_489 :
    b6r3a_01_evBoxOk 4 ⟨10969, 11001, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_490 :
    b6r3a_01_evBoxOk 4 ⟨11001, 11033, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_491 :
    b6r3a_01_evBoxOk 4 ⟨11033, 11065, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_492 :
    b6r3a_01_evBoxOk 4 ⟨11065, 11097, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_493 :
    b6r3a_01_evBoxOk 4 ⟨11097, 11129, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_494 :
    b6r3a_01_evBoxOk 4 ⟨11129, 11161, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_495 :
    b6r3a_01_evBoxOk 4 ⟨11161, 11193, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_496 :
    b6r3a_01_evBoxOk 4 ⟨11193, 11225, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_497 :
    b6r3a_01_evBoxOk 4 ⟨11225, 11257, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_498 :
    b6r3a_01_evBoxOk 4 ⟨11257, 11289, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_499 :
    b6r3a_01_evBoxOk 4 ⟨11289, 11321, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_500 :
    b6r3a_01_evBoxOk 4 ⟨11321, 11353, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_501 :
    b6r3a_01_evBoxOk 4 ⟨11353, 11385, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_502 :
    b6r3a_01_evBoxOk 4 ⟨11385, 11417, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_503 :
    b6r3a_01_evBoxOk 4 ⟨11417, 11449, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_504 :
    b6r3a_01_evBoxOk 4 ⟨11449, 11481, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_505 :
    b6r3a_01_evBoxOk 4 ⟨11481, 11513, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_506 :
    b6r3a_01_evBoxOk 4 ⟨11513, 11545, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_507 :
    b6r3a_01_evBoxOk 4 ⟨11545, 11577, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_508 :
    b6r3a_01_evBoxOk 4 ⟨11577, 11641, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_509 :
    b6r3a_01_evBoxOk 4 ⟨11641, 11705, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_510 :
    b6r3a_01_evBoxOk 4 ⟨11705, 11769, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_511 :
    b6r3a_01_evBoxOk 4 ⟨11769, 11833, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_512 :
    b6r3a_01_evBoxOk 4 ⟨11833, 11897, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_513 :
    b6r3a_01_evBoxOk 4 ⟨11897, 11961, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_514 :
    b6r3a_01_evBoxOk 4 ⟨11961, 12025, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_515 :
    b6r3a_01_evBoxOk 4 ⟨12025, 12089, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_516 :
    b6r3a_01_evBoxOk 4 ⟨12089, 12153, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_517 :
    b6r3a_01_evBoxOk 4 ⟨12153, 12217, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_518 :
    b6r3a_01_evBoxOk 4 ⟨12217, 12281, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_519 :
    b6r3a_01_evBoxOk 4 ⟨12281, 12345, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_520 :
    b6r3a_01_evBoxOk 4 ⟨12345, 12409, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_521 :
    b6r3a_01_evBoxOk 4 ⟨12409, 12473, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_522 :
    b6r3a_01_evBoxOk 4 ⟨12473, 12537, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_523 :
    b6r3a_01_evBoxOk 4 ⟨12537, 12601, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_524 :
    b6r3a_01_evBoxOk 4 ⟨12601, 12665, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_525 :
    b6r3a_01_evBoxOk 4 ⟨12665, 12729, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_526 :
    b6r3a_01_evBoxOk 4 ⟨12729, 12793, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_527 :
    b6r3a_01_evBoxOk 4 ⟨12793, 12921, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_528 :
    b6r3a_01_evBoxOk 4 ⟨12921, 13049, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_529 :
    b6r3a_01_evBoxOk 4 ⟨13049, 13177, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_530 :
    b6r3a_01_evBoxOk 4 ⟨13177, 13305, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_531 :
    b6r3a_01_evBoxOk 4 ⟨13305, 13433, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_532 :
    b6r3a_01_evBoxOk 4 ⟨13433, 13561, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_533 :
    b6r3a_01_evBoxOk 4 ⟨13561, 13689, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_534 :
    b6r3a_01_evBoxOk 4 ⟨13689, 13817, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_535 :
    b6r3a_01_evBoxOk 4 ⟨13817, 13945, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_536 :
    b6r3a_01_evBoxOk 4 ⟨13945, 14073, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_537 :
    b6r3a_01_evBoxOk 4 ⟨14073, 14201, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_538 :
    b6r3a_01_evBoxOk 4 ⟨14201, 14329, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_539 :
    b6r3a_01_evBoxOk 4 ⟨14329, 14457, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_540 :
    b6r3a_01_evBoxOk 4 ⟨14457, 14585, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_541 :
    b6r3a_01_evBoxOk 4 ⟨14585, 14713, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_542 :
    b6r3a_01_evBoxOk 4 ⟨14713, 14841, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_543 :
    b6r3a_01_evBoxOk 4 ⟨14841, 14969, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_544 :
    b6r3a_01_evBoxOk 4 ⟨14969, 15097, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_545 :
    b6r3a_01_evBoxOk 4 ⟨15097, 15353, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_546 :
    b6r3a_01_evBoxOk 4 ⟨15353, 15609, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_547 :
    b6r3a_01_evBoxOk 4 ⟨15609, 15865, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_548 :
    b6r3a_01_evBoxOk 4 ⟨15865, 16121, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_549 :
    b6r3a_01_evBoxOk 4 ⟨16121, 16377, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_550 :
    b6r3a_01_evBoxOk 4 ⟨16377, 16633, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_551 :
    b6r3a_01_evBoxOk 4 ⟨16633, 16889, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_552 :
    b6r3a_01_evBoxOk 4 ⟨16889, 17145, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_553 :
    b6r3a_01_evBoxOk 4 ⟨17145, 17401, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_554 :
    b6r3a_01_evBoxOk 4 ⟨17401, 17657, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_555 :
    b6r3a_01_evBoxOk 4 ⟨17657, 17913, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_556 :
    b6r3a_01_evBoxOk 4 ⟨17913, 18169, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_557 :
    b6r3a_01_evBoxOk 4 ⟨18169, 18425, 1024, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_558 :
    b6r3a_01_evBoxOk 4 ⟨18425, 18681, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_559 :
    b6r3a_01_evBoxOk 4 ⟨18681, 18937, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_560 :
    b6r3a_01_evBoxOk 4 ⟨18937, 19193, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_561 :
    b6r3a_01_evBoxOk 4 ⟨19193, 19449, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_562 :
    b6r3a_01_evBoxOk 4 ⟨19449, 19705, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_563 :
    b6r3a_01_evBoxOk 4 ⟨19705, 20217, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_564 :
    b6r3a_01_evBoxOk 4 ⟨20217, 20729, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_565 :
    b6r3a_01_evBoxOk 4 ⟨20729, 21241, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_566 :
    b6r3a_01_evBoxOk 4 ⟨21241, 21753, 1024, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_567 :
    b6r3a_01_evBoxOk 4 ⟨21753, 22265, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_568 :
    b6r3a_01_evBoxOk 4 ⟨22265, 22777, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_569 :
    b6r3a_01_evBoxOk 4 ⟨22777, 23289, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_570 :
    b6r3a_01_evBoxOk 4 ⟨23289, 23801, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_571 :
    b6r3a_01_evBoxOk 4 ⟨23801, 24313, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_572 :
    b6r3a_01_evBoxOk 4 ⟨24313, 24825, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_573 :
    b6r3a_01_evBoxOk 4 ⟨24825, 25337, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_574 :
    b6r3a_01_evBoxOk 4 ⟨25337, 25849, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_575 :
    b6r3a_01_evBoxOk 4 ⟨25849, 26361, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_576 :
    b6r3a_01_evBoxOk 4 ⟨26361, 26873, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_577 :
    b6r3a_01_evBoxOk 4 ⟨26873, 27385, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_578 :
    b6r3a_01_evBoxOk 4 ⟨27385, 27897, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_579 :
    b6r3a_01_evBoxOk 4 ⟨27897, 28409, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_580 :
    b6r3a_01_evBoxOk 4 ⟨28409, 28921, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_581 :
    b6r3a_01_evBoxOk 4 ⟨28921, 29433, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_582 :
    b6r3a_01_evBoxOk 4 ⟨29433, 30457, 1024, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_583 :
    b6r3a_01_evBoxOk 4 ⟨30457, 31481, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_584 :
    b6r3a_01_evBoxOk 4 ⟨31481, 32505, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_585 :
    b6r3a_01_evBoxOk 4 ⟨32505, 33529, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_586 :
    b6r3a_01_evBoxOk 4 ⟨33529, 34553, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_587 :
    b6r3a_01_evBoxOk 4 ⟨34553, 35577, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_588 :
    b6r3a_01_evBoxOk 4 ⟨35577, 36601, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_589 :
    b6r3a_01_evBoxOk 4 ⟨36601, 37625, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_590 :
    b6r3a_01_evBoxOk 4 ⟨37625, 38649, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_591 :
    b6r3a_01_evBoxOk 4 ⟨38649, 39673, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_592 :
    b6r3a_01_evBoxOk 4 ⟨39673, 40697, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_593 :
    b6r3a_01_evBoxOk 4 ⟨40697, 41721, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_594 :
    b6r3a_01_evBoxOk 4 ⟨41721, 42745, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_595 :
    b6r3a_01_evBoxOk 4 ⟨42745, 43769, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_596 :
    b6r3a_01_evBoxOk 4 ⟨43769, 44793, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_597 :
    b6r3a_01_evBoxOk 4 ⟨44793, 45817, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_598 :
    b6r3a_01_evBoxOk 4 ⟨45817, 46841, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_599 :
    b6r3a_01_evBoxOk 4 ⟨46841, 47865, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_600 :
    b6r3a_01_evBoxOk 4 ⟨47865, 49152, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      5513 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      5 1 (b6r3a_01_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_59 <|
  hr
private theorem b6r3a_01_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      6089 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      5513 1024 (b6r3a_01_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_119 <|
  hr
private theorem b6r3a_01_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      7489 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      6089 1024 (b6r3a_01_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_179 <|
  hr
private theorem b6r3a_01_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      7969 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      7489 1024 (b6r3a_01_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_239 <|
  hr
private theorem b6r3a_01_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      8449 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      7969 1024 (b6r3a_01_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_299 <|
  hr
private theorem b6r3a_01_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      9225 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      8449 1024 (b6r3a_01_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_359 <|
  hr
private theorem b6r3a_01_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      10185 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      9225 1024 (b6r3a_01_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_419 <|
  hr
private theorem b6r3a_01_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      10809 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      10185 1024 (b6r3a_01_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_479 <|
  hr
private theorem b6r3a_01_ev4_ok_s8 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      14457 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      10809 1024 (b6r3a_01_ev4_boxes_c8 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_521 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_522 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_523 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_524 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_525 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_526 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_527 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_528 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_529 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_530 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_531 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_532 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_533 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_534 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_535 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_536 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_537 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_538 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_539 <|
  hr
private theorem b6r3a_01_ev4_ok_s9 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      47865 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      14457 1024 (b6r3a_01_ev4_boxes_c9 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_540 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_541 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_542 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_543 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_544 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_545 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_546 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_547 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_548 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_549 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_550 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_551 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_552 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_553 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_554 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_555 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_556 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_557 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_558 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_559 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_560 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_561 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_562 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_563 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_564 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_565 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_566 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_567 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_568 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_569 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_570 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_571 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_572 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_573 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_574 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_575 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_576 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_577 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_578 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_579 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_580 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_581 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_582 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_583 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_584 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_585 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_586 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_587 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_588 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_589 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_590 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_591 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_592 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_593 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_594 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_595 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_596 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_597 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_598 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_599 <|
  hr
private theorem b6r3a_01_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      47865 1024 b6r3a_01_ev4_boxes_c10 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev4_600 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r3a_01_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      4 48 1
      5 1 b6r3a_01_ev4_boxes = true :=
  b6r3a_01_ev4_ok_s0 <|
  b6r3a_01_ev4_ok_s1 <|
  b6r3a_01_ev4_ok_s2 <|
  b6r3a_01_ev4_ok_s3 <|
  b6r3a_01_ev4_ok_s4 <|
  b6r3a_01_ev4_ok_s5 <|
  b6r3a_01_ev4_ok_s6 <|
  b6r3a_01_ev4_ok_s7 <|
  b6r3a_01_ev4_ok_s8 <|
  b6r3a_01_ev4_ok_s9 <|
  b6r3a_01_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
