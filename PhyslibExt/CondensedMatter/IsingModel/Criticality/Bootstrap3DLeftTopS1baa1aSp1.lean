/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aCore

/-!
# Single Spin Chunk 1 for `[0.5016875, 0.50178125] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS1baa1a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa1a_sp4_0 :
    ltS1baa1a_boxOk 4 ⟨5120, 5121, 1024, 33, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_1 :
    ltS1baa1a_boxOk 4 ⟨5121, 5123, 1024, 33, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_2 :
    ltS1baa1a_boxOk 4 ⟨5123, 5125, 1024, 33, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_3 :
    ltS1baa1a_boxOk 4 ⟨5125, 5127, 1024, 33, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_4 :
    ltS1baa1a_boxOk 4 ⟨5127, 5129, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_5 :
    ltS1baa1a_boxOk 4 ⟨5129, 5133, 1024, 33, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_6 :
    ltS1baa1a_boxOk 4 ⟨5133, 5137, 1024, 33, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_7 :
    ltS1baa1a_boxOk 4 ⟨5137, 5141, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_8 :
    ltS1baa1a_boxOk 4 ⟨5141, 5145, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_9 :
    ltS1baa1a_boxOk 4 ⟨5145, 5149, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_10 :
    ltS1baa1a_boxOk 4 ⟨5149, 5153, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_11 :
    ltS1baa1a_boxOk 4 ⟨5153, 5157, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_12 :
    ltS1baa1a_boxOk 4 ⟨5157, 5161, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_13 :
    ltS1baa1a_boxOk 4 ⟨5161, 5165, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_14 :
    ltS1baa1a_boxOk 4 ⟨5165, 5169, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_15 :
    ltS1baa1a_boxOk 4 ⟨5169, 5173, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_16 :
    ltS1baa1a_boxOk 4 ⟨5173, 5181, 1024, 33, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_17 :
    ltS1baa1a_boxOk 4 ⟨5181, 5189, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_18 :
    ltS1baa1a_boxOk 4 ⟨5189, 5197, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_19 :
    ltS1baa1a_boxOk 4 ⟨5197, 5205, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_20 :
    ltS1baa1a_boxOk 4 ⟨5205, 5213, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_21 :
    ltS1baa1a_boxOk 4 ⟨5213, 5221, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_22 :
    ltS1baa1a_boxOk 4 ⟨5221, 5229, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_23 :
    ltS1baa1a_boxOk 4 ⟨5229, 5237, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_24 :
    ltS1baa1a_boxOk 4 ⟨5237, 5245, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_25 :
    ltS1baa1a_boxOk 4 ⟨5245, 5253, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_26 :
    ltS1baa1a_boxOk 4 ⟨5253, 5261, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_27 :
    ltS1baa1a_boxOk 4 ⟨5261, 5269, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_28 :
    ltS1baa1a_boxOk 4 ⟨5269, 5277, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_29 :
    ltS1baa1a_boxOk 4 ⟨5277, 5285, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_30 :
    ltS1baa1a_boxOk 4 ⟨5285, 5293, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_31 :
    ltS1baa1a_boxOk 4 ⟨5293, 5301, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_32 :
    ltS1baa1a_boxOk 4 ⟨5301, 5309, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_33 :
    ltS1baa1a_boxOk 4 ⟨5309, 5317, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_34 :
    ltS1baa1a_boxOk 4 ⟨5317, 5325, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_35 :
    ltS1baa1a_boxOk 4 ⟨5325, 5333, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_36 :
    ltS1baa1a_boxOk 4 ⟨5333, 5341, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_37 :
    ltS1baa1a_boxOk 4 ⟨5341, 5349, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_38 :
    ltS1baa1a_boxOk 4 ⟨5349, 5357, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_39 :
    ltS1baa1a_boxOk 4 ⟨5357, 5365, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_40 :
    ltS1baa1a_boxOk 4 ⟨5365, 5381, 1024, 33, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_41 :
    ltS1baa1a_boxOk 4 ⟨5381, 5397, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_42 :
    ltS1baa1a_boxOk 4 ⟨5397, 5413, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_43 :
    ltS1baa1a_boxOk 4 ⟨5413, 5429, 1024, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_44 :
    ltS1baa1a_boxOk 4 ⟨5429, 5445, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_45 :
    ltS1baa1a_boxOk 4 ⟨5445, 5461, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_46 :
    ltS1baa1a_boxOk 4 ⟨5461, 5477, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_47 :
    ltS1baa1a_boxOk 4 ⟨5477, 5493, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_48 :
    ltS1baa1a_boxOk 4 ⟨5493, 5509, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_49 :
    ltS1baa1a_boxOk 4 ⟨5509, 5525, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_50 :
    ltS1baa1a_boxOk 4 ⟨5525, 5541, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_51 :
    ltS1baa1a_boxOk 4 ⟨5541, 5557, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_52 :
    ltS1baa1a_boxOk 4 ⟨5557, 5573, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_53 :
    ltS1baa1a_boxOk 4 ⟨5573, 5589, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_54 :
    ltS1baa1a_boxOk 4 ⟨5589, 5605, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_55 :
    ltS1baa1a_boxOk 4 ⟨5605, 5621, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_56 :
    ltS1baa1a_boxOk 4 ⟨5621, 5637, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_57 :
    ltS1baa1a_boxOk 4 ⟨5637, 5653, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_58 :
    ltS1baa1a_boxOk 4 ⟨5653, 5669, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_59 :
    ltS1baa1a_boxOk 4 ⟨5669, 5685, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_60 :
    ltS1baa1a_boxOk 4 ⟨5685, 5701, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_61 :
    ltS1baa1a_boxOk 4 ⟨5701, 5717, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_62 :
    ltS1baa1a_boxOk 4 ⟨5717, 5733, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_63 :
    ltS1baa1a_boxOk 4 ⟨5733, 5749, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_64 :
    ltS1baa1a_boxOk 4 ⟨5749, 5765, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_65 :
    ltS1baa1a_boxOk 4 ⟨5765, 5781, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_66 :
    ltS1baa1a_boxOk 4 ⟨5781, 5797, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_67 :
    ltS1baa1a_boxOk 4 ⟨5797, 5813, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_68 :
    ltS1baa1a_boxOk 4 ⟨5813, 5829, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_69 :
    ltS1baa1a_boxOk 4 ⟨5829, 5845, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_70 :
    ltS1baa1a_boxOk 4 ⟨5845, 5861, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_71 :
    ltS1baa1a_boxOk 4 ⟨5861, 5877, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_72 :
    ltS1baa1a_boxOk 4 ⟨5877, 5893, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_73 :
    ltS1baa1a_boxOk 4 ⟨5893, 5909, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_74 :
    ltS1baa1a_boxOk 4 ⟨5909, 5925, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_75 :
    ltS1baa1a_boxOk 4 ⟨5925, 5941, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_76 :
    ltS1baa1a_boxOk 4 ⟨5941, 5957, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_77 :
    ltS1baa1a_boxOk 4 ⟨5957, 5973, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_78 :
    ltS1baa1a_boxOk 4 ⟨5973, 5989, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_79 :
    ltS1baa1a_boxOk 4 ⟨5989, 6005, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_80 :
    ltS1baa1a_boxOk 4 ⟨6005, 6021, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_81 :
    ltS1baa1a_boxOk 4 ⟨6021, 6037, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_82 :
    ltS1baa1a_boxOk 4 ⟨6037, 6053, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_83 :
    ltS1baa1a_boxOk 4 ⟨6053, 6069, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_84 :
    ltS1baa1a_boxOk 4 ⟨6069, 6085, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_85 :
    ltS1baa1a_boxOk 4 ⟨6085, 6101, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_86 :
    ltS1baa1a_boxOk 4 ⟨6101, 6117, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_87 :
    ltS1baa1a_boxOk 4 ⟨6117, 6133, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_88 :
    ltS1baa1a_boxOk 4 ⟨6133, 6149, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_89 :
    ltS1baa1a_boxOk 4 ⟨6149, 6165, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_90 :
    ltS1baa1a_boxOk 4 ⟨6165, 6181, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_91 :
    ltS1baa1a_boxOk 4 ⟨6181, 6197, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_92 :
    ltS1baa1a_boxOk 4 ⟨6197, 6213, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_93 :
    ltS1baa1a_boxOk 4 ⟨6213, 6229, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_94 :
    ltS1baa1a_boxOk 4 ⟨6229, 6245, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_95 :
    ltS1baa1a_boxOk 4 ⟨6245, 6261, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_96 :
    ltS1baa1a_boxOk 4 ⟨6261, 6277, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_97 :
    ltS1baa1a_boxOk 4 ⟨6277, 6293, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_98 :
    ltS1baa1a_boxOk 4 ⟨6293, 6309, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_99 :
    ltS1baa1a_boxOk 4 ⟨6309, 6325, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_100 :
    ltS1baa1a_boxOk 4 ⟨6325, 6341, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_101 :
    ltS1baa1a_boxOk 4 ⟨6341, 6357, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_102 :
    ltS1baa1a_boxOk 4 ⟨6357, 6373, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_103 :
    ltS1baa1a_boxOk 4 ⟨6373, 6389, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_104 :
    ltS1baa1a_boxOk 4 ⟨6389, 6405, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_105 :
    ltS1baa1a_boxOk 4 ⟨6405, 6421, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_106 :
    ltS1baa1a_boxOk 4 ⟨6421, 6437, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_107 :
    ltS1baa1a_boxOk 4 ⟨6437, 6453, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_108 :
    ltS1baa1a_boxOk 4 ⟨6453, 6469, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_109 :
    ltS1baa1a_boxOk 4 ⟨6469, 6485, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_110 :
    ltS1baa1a_boxOk 4 ⟨6485, 6501, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_111 :
    ltS1baa1a_boxOk 4 ⟨6501, 6517, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_112 :
    ltS1baa1a_boxOk 4 ⟨6517, 6533, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_113 :
    ltS1baa1a_boxOk 4 ⟨6533, 6549, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_114 :
    ltS1baa1a_boxOk 4 ⟨6549, 6565, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_115 :
    ltS1baa1a_boxOk 4 ⟨6565, 6581, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_116 :
    ltS1baa1a_boxOk 4 ⟨6581, 6597, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_117 :
    ltS1baa1a_boxOk 4 ⟨6597, 6613, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_118 :
    ltS1baa1a_boxOk 4 ⟨6613, 6629, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_119 :
    ltS1baa1a_boxOk 4 ⟨6629, 6645, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_120 :
    ltS1baa1a_boxOk 4 ⟨6645, 6661, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_121 :
    ltS1baa1a_boxOk 4 ⟨6661, 6677, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_122 :
    ltS1baa1a_boxOk 4 ⟨6677, 6693, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_123 :
    ltS1baa1a_boxOk 4 ⟨6693, 6709, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_124 :
    ltS1baa1a_boxOk 4 ⟨6709, 6725, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_125 :
    ltS1baa1a_boxOk 4 ⟨6725, 6741, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_126 :
    ltS1baa1a_boxOk 4 ⟨6741, 6757, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_127 :
    ltS1baa1a_boxOk 4 ⟨6757, 6773, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_128 :
    ltS1baa1a_boxOk 4 ⟨6773, 6789, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_129 :
    ltS1baa1a_boxOk 4 ⟨6789, 6805, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_130 :
    ltS1baa1a_boxOk 4 ⟨6805, 6821, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_131 :
    ltS1baa1a_boxOk 4 ⟨6821, 6837, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_132 :
    ltS1baa1a_boxOk 4 ⟨6837, 6853, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_133 :
    ltS1baa1a_boxOk 4 ⟨6853, 6869, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_134 :
    ltS1baa1a_boxOk 4 ⟨6869, 6877, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_135 :
    ltS1baa1a_boxOk 4 ⟨6877, 6885, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_136 :
    ltS1baa1a_boxOk 4 ⟨6885, 6893, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_137 :
    ltS1baa1a_boxOk 4 ⟨6893, 6901, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_138 :
    ltS1baa1a_boxOk 4 ⟨6901, 6909, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_139 :
    ltS1baa1a_boxOk 4 ⟨6909, 6917, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_140 :
    ltS1baa1a_boxOk 4 ⟨6917, 6925, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_141 :
    ltS1baa1a_boxOk 4 ⟨6925, 6933, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_142 :
    ltS1baa1a_boxOk 4 ⟨6933, 6941, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_143 :
    ltS1baa1a_boxOk 4 ⟨6941, 6949, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_144 :
    ltS1baa1a_boxOk 4 ⟨6949, 6957, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_145 :
    ltS1baa1a_boxOk 4 ⟨6957, 6965, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_146 :
    ltS1baa1a_boxOk 4 ⟨6965, 6973, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_147 :
    ltS1baa1a_boxOk 4 ⟨6973, 6981, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_148 :
    ltS1baa1a_boxOk 4 ⟨6981, 6989, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_149 :
    ltS1baa1a_boxOk 4 ⟨6989, 6997, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_150 :
    ltS1baa1a_boxOk 4 ⟨6997, 7005, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_151 :
    ltS1baa1a_boxOk 4 ⟨7005, 7013, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_152 :
    ltS1baa1a_boxOk 4 ⟨7013, 7021, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_153 :
    ltS1baa1a_boxOk 4 ⟨7021, 7029, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_154 :
    ltS1baa1a_boxOk 4 ⟨7029, 7037, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_155 :
    ltS1baa1a_boxOk 4 ⟨7037, 7045, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_156 :
    ltS1baa1a_boxOk 4 ⟨7045, 7053, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_157 :
    ltS1baa1a_boxOk 4 ⟨7053, 7061, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_158 :
    ltS1baa1a_boxOk 4 ⟨7061, 7069, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_159 :
    ltS1baa1a_boxOk 4 ⟨7069, 7077, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_160 :
    ltS1baa1a_boxOk 4 ⟨7077, 7085, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_161 :
    ltS1baa1a_boxOk 4 ⟨7085, 7093, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_162 :
    ltS1baa1a_boxOk 4 ⟨7093, 7101, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_163 :
    ltS1baa1a_boxOk 4 ⟨7101, 7109, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_164 :
    ltS1baa1a_boxOk 4 ⟨7109, 7117, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_165 :
    ltS1baa1a_boxOk 4 ⟨7117, 7125, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_166 :
    ltS1baa1a_boxOk 4 ⟨7125, 7133, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_167 :
    ltS1baa1a_boxOk 4 ⟨7133, 7149, 1024, 32, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_168 :
    ltS1baa1a_boxOk 4 ⟨7149, 7165, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_169 :
    ltS1baa1a_boxOk 4 ⟨7165, 7181, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_170 :
    ltS1baa1a_boxOk 4 ⟨7181, 7197, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_171 :
    ltS1baa1a_boxOk 4 ⟨7197, 7213, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_172 :
    ltS1baa1a_boxOk 4 ⟨7213, 7229, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_173 :
    ltS1baa1a_boxOk 4 ⟨7229, 7245, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_174 :
    ltS1baa1a_boxOk 4 ⟨7245, 7261, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_175 :
    ltS1baa1a_boxOk 4 ⟨7261, 7277, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_176 :
    ltS1baa1a_boxOk 4 ⟨7277, 7293, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_177 :
    ltS1baa1a_boxOk 4 ⟨7293, 7309, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_178 :
    ltS1baa1a_boxOk 4 ⟨7309, 7325, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_179 :
    ltS1baa1a_boxOk 4 ⟨7325, 7341, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_180 :
    ltS1baa1a_boxOk 4 ⟨7341, 7357, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_181 :
    ltS1baa1a_boxOk 4 ⟨7357, 7373, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_182 :
    ltS1baa1a_boxOk 4 ⟨7373, 7389, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_183 :
    ltS1baa1a_boxOk 4 ⟨7389, 7405, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_184 :
    ltS1baa1a_boxOk 4 ⟨7405, 7421, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_185 :
    ltS1baa1a_boxOk 4 ⟨7421, 7437, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_186 :
    ltS1baa1a_boxOk 4 ⟨7437, 7453, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_187 :
    ltS1baa1a_boxOk 4 ⟨7453, 7469, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_188 :
    ltS1baa1a_boxOk 4 ⟨7469, 7485, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_189 :
    ltS1baa1a_boxOk 4 ⟨7485, 7501, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_190 :
    ltS1baa1a_boxOk 4 ⟨7501, 7517, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_191 :
    ltS1baa1a_boxOk 4 ⟨7517, 7533, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_192 :
    ltS1baa1a_boxOk 4 ⟨7533, 7549, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_193 :
    ltS1baa1a_boxOk 4 ⟨7549, 7565, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_194 :
    ltS1baa1a_boxOk 4 ⟨7565, 7581, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_195 :
    ltS1baa1a_boxOk 4 ⟨7581, 7597, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_196 :
    ltS1baa1a_boxOk 4 ⟨7597, 7613, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_197 :
    ltS1baa1a_boxOk 4 ⟨7613, 7629, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_198 :
    ltS1baa1a_boxOk 4 ⟨7629, 7645, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_199 :
    ltS1baa1a_boxOk 4 ⟨7645, 7661, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_200 :
    ltS1baa1a_boxOk 4 ⟨7661, 7677, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_201 :
    ltS1baa1a_boxOk 4 ⟨7677, 7693, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_202 :
    ltS1baa1a_boxOk 4 ⟨7693, 7709, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_203 :
    ltS1baa1a_boxOk 4 ⟨7709, 7725, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_204 :
    ltS1baa1a_boxOk 4 ⟨7725, 7741, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_205 :
    ltS1baa1a_boxOk 4 ⟨7741, 7757, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_206 :
    ltS1baa1a_boxOk 4 ⟨7757, 7773, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_207 :
    ltS1baa1a_boxOk 4 ⟨7773, 7805, 1024, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_208 :
    ltS1baa1a_boxOk 4 ⟨7805, 7837, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_209 :
    ltS1baa1a_boxOk 4 ⟨7837, 7869, 1024, 32, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_210 :
    ltS1baa1a_boxOk 4 ⟨7869, 7901, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_211 :
    ltS1baa1a_boxOk 4 ⟨7901, 7933, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_212 :
    ltS1baa1a_boxOk 4 ⟨7933, 7965, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_213 :
    ltS1baa1a_boxOk 4 ⟨7965, 7997, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_214 :
    ltS1baa1a_boxOk 4 ⟨7997, 8029, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_215 :
    ltS1baa1a_boxOk 4 ⟨8029, 8061, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_216 :
    ltS1baa1a_boxOk 4 ⟨8061, 8093, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_217 :
    ltS1baa1a_boxOk 4 ⟨8093, 8125, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_218 :
    ltS1baa1a_boxOk 4 ⟨8125, 8157, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_219 :
    ltS1baa1a_boxOk 4 ⟨8157, 8189, 1024, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_220 :
    ltS1baa1a_boxOk 4 ⟨8189, 8221, 1024, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_221 :
    ltS1baa1a_boxOk 4 ⟨8221, 8253, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_222 :
    ltS1baa1a_boxOk 4 ⟨8253, 8285, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_223 :
    ltS1baa1a_boxOk 4 ⟨8285, 8317, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_224 :
    ltS1baa1a_boxOk 4 ⟨8317, 8349, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_225 :
    ltS1baa1a_boxOk 4 ⟨8349, 8381, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_226 :
    ltS1baa1a_boxOk 4 ⟨8381, 8413, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_227 :
    ltS1baa1a_boxOk 4 ⟨8413, 8445, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_228 :
    ltS1baa1a_boxOk 4 ⟨8445, 8477, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_229 :
    ltS1baa1a_boxOk 4 ⟨8477, 8509, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_230 :
    ltS1baa1a_boxOk 4 ⟨8509, 8541, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_231 :
    ltS1baa1a_boxOk 4 ⟨8541, 8573, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_232 :
    ltS1baa1a_boxOk 4 ⟨8573, 8605, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_233 :
    ltS1baa1a_boxOk 4 ⟨8605, 8637, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_234 :
    ltS1baa1a_boxOk 4 ⟨8637, 8669, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_235 :
    ltS1baa1a_boxOk 4 ⟨8669, 8701, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_236 :
    ltS1baa1a_boxOk 4 ⟨8701, 8765, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_237 :
    ltS1baa1a_boxOk 4 ⟨8765, 8829, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_238 :
    ltS1baa1a_boxOk 4 ⟨8829, 8893, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_239 :
    ltS1baa1a_boxOk 4 ⟨8893, 8957, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_240 :
    ltS1baa1a_boxOk 4 ⟨8957, 9021, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_241 :
    ltS1baa1a_boxOk 4 ⟨9021, 9085, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_242 :
    ltS1baa1a_boxOk 4 ⟨9085, 9149, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_243 :
    ltS1baa1a_boxOk 4 ⟨9149, 9213, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_244 :
    ltS1baa1a_boxOk 4 ⟨9213, 9277, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_245 :
    ltS1baa1a_boxOk 4 ⟨9277, 9341, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_246 :
    ltS1baa1a_boxOk 4 ⟨9341, 9405, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_247 :
    ltS1baa1a_boxOk 4 ⟨9405, 9469, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_248 :
    ltS1baa1a_boxOk 4 ⟨9469, 9533, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_249 :
    ltS1baa1a_boxOk 4 ⟨9533, 9597, 1024, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_250 :
    ltS1baa1a_boxOk 4 ⟨9597, 9661, 1024, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_251 :
    ltS1baa1a_boxOk 4 ⟨9661, 9725, 1024, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_252 :
    ltS1baa1a_boxOk 4 ⟨9725, 9789, 1024, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_253 :
    ltS1baa1a_boxOk 4 ⟨9789, 9853, 1024, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_254 :
    ltS1baa1a_boxOk 4 ⟨9853, 9917, 1024, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_255 :
    ltS1baa1a_boxOk 4 ⟨9917, 9981, 1024, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_256 :
    ltS1baa1a_boxOk 4 ⟨9981, 10045, 1024, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_257 :
    ltS1baa1a_boxOk 4 ⟨10045, 10109, 1024, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_258 :
    ltS1baa1a_boxOk 4 ⟨10109, 10237, 1024, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_259 :
    ltS1baa1a_boxOk 4 ⟨10237, 10365, 1024, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_260 :
    ltS1baa1a_boxOk 4 ⟨10365, 10493, 1024, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_261 :
    ltS1baa1a_boxOk 4 ⟨10493, 10621, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_262 :
    ltS1baa1a_boxOk 4 ⟨10621, 10749, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_263 :
    ltS1baa1a_boxOk 4 ⟨10749, 10877, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_264 :
    ltS1baa1a_boxOk 4 ⟨10877, 11005, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_265 :
    ltS1baa1a_boxOk 4 ⟨11005, 11133, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_266 :
    ltS1baa1a_boxOk 4 ⟨11133, 11261, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_267 :
    ltS1baa1a_boxOk 4 ⟨11261, 11389, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_268 :
    ltS1baa1a_boxOk 4 ⟨11389, 11517, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_269 :
    ltS1baa1a_boxOk 4 ⟨11517, 11645, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_270 :
    ltS1baa1a_boxOk 4 ⟨11645, 11773, 1024, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_271 :
    ltS1baa1a_boxOk 4 ⟨11773, 11901, 1024, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_272 :
    ltS1baa1a_boxOk 4 ⟨11901, 12029, 1024, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_273 :
    ltS1baa1a_boxOk 4 ⟨12029, 12157, 1024, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_274 :
    ltS1baa1a_boxOk 4 ⟨12157, 12285, 1024, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_275 :
    ltS1baa1a_boxOk 4 ⟨12285, 12413, 1024, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_276 :
    ltS1baa1a_boxOk 4 ⟨12413, 12669, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_277 :
    ltS1baa1a_boxOk 4 ⟨12669, 12925, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_278 :
    ltS1baa1a_boxOk 4 ⟨12925, 13181, 1024, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_279 :
    ltS1baa1a_boxOk 4 ⟨13181, 13437, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_280 :
    ltS1baa1a_boxOk 4 ⟨13437, 13693, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_281 :
    ltS1baa1a_boxOk 4 ⟨13693, 13949, 1024, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_282 :
    ltS1baa1a_boxOk 4 ⟨13949, 14205, 1024, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_283 :
    ltS1baa1a_boxOk 4 ⟨14205, 14461, 1024, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_284 :
    ltS1baa1a_boxOk 4 ⟨14461, 14717, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_285 :
    ltS1baa1a_boxOk 4 ⟨14717, 14973, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_286 :
    ltS1baa1a_boxOk 4 ⟨14973, 15229, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_287 :
    ltS1baa1a_boxOk 4 ⟨15229, 15485, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_288 :
    ltS1baa1a_boxOk 4 ⟨15485, 15741, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_289 :
    ltS1baa1a_boxOk 4 ⟨15741, 15997, 1024, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_290 :
    ltS1baa1a_boxOk 4 ⟨15997, 16509, 1024, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_291 :
    ltS1baa1a_boxOk 4 ⟨16509, 17021, 1024, 27, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_292 :
    ltS1baa1a_boxOk 4 ⟨17021, 17533, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_293 :
    ltS1baa1a_boxOk 4 ⟨17533, 18045, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_294 :
    ltS1baa1a_boxOk 4 ⟨18045, 18557, 1024, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_295 :
    ltS1baa1a_boxOk 4 ⟨18557, 19069, 1024, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_296 :
    ltS1baa1a_boxOk 4 ⟨19069, 19581, 1024, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_297 :
    ltS1baa1a_boxOk 4 ⟨19581, 20093, 1024, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_298 :
    ltS1baa1a_boxOk 4 ⟨20093, 20605, 1024, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_299 :
    ltS1baa1a_boxOk 4 ⟨20605, 21117, 1024, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_300 :
    ltS1baa1a_boxOk 4 ⟨21117, 21629, 1024, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_301 :
    ltS1baa1a_boxOk 4 ⟨21629, 22141, 1024, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_302 :
    ltS1baa1a_boxOk 4 ⟨22141, 22653, 1024, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_303 :
    ltS1baa1a_boxOk 4 ⟨22653, 23677, 1024, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_304 :
    ltS1baa1a_boxOk 4 ⟨23677, 24701, 1024, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_305 :
    ltS1baa1a_boxOk 4 ⟨24701, 25725, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_306 :
    ltS1baa1a_boxOk 4 ⟨25725, 26749, 1024, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_307 :
    ltS1baa1a_boxOk 4 ⟨26749, 27773, 1024, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_308 :
    ltS1baa1a_boxOk 4 ⟨27773, 28797, 1024, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_309 :
    ltS1baa1a_boxOk 4 ⟨28797, 29821, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_310 :
    ltS1baa1a_boxOk 4 ⟨29821, 30845, 1024, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_311 :
    ltS1baa1a_boxOk 4 ⟨30845, 31869, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_312 :
    ltS1baa1a_boxOk 4 ⟨31869, 32893, 1024, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_313 :
    ltS1baa1a_boxOk 4 ⟨32893, 33917, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_314 :
    ltS1baa1a_boxOk 4 ⟨33917, 34941, 1024, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_315 :
    ltS1baa1a_boxOk 4 ⟨34941, 36989, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_316 :
    ltS1baa1a_boxOk 4 ⟨36989, 39037, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_317 :
    ltS1baa1a_boxOk 4 ⟨39037, 41085, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_318 :
    ltS1baa1a_boxOk 4 ⟨41085, 43133, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_319 :
    ltS1baa1a_boxOk 4 ⟨43133, 45181, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_320 :
    ltS1baa1a_boxOk 4 ⟨45181, 47229, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_321 :
    ltS1baa1a_boxOk 4 ⟨47229, 49277, 1024, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_322 :
    ltS1baa1a_boxOk 4 ⟨49277, 51325, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_323 :
    ltS1baa1a_boxOk 4 ⟨51325, 53373, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_324 :
    ltS1baa1a_boxOk 4 ⟨53373, 55421, 1024, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_325 :
    ltS1baa1a_boxOk 4 ⟨55421, 57469, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_326 :
    ltS1baa1a_boxOk 4 ⟨57469, 61565, 1024, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_327 :
    ltS1baa1a_boxOk 4 ⟨61565, 65661, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_328 :
    ltS1baa1a_boxOk 4 ⟨131322, 137341, 2048, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_329 :
    ltS1baa1a_boxOk 4 ⟨137341, 143360, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      5685 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      5 1 (ltS1baa1a_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_59 <|
  hr
private theorem ltS1baa1a_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      6645 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      5685 1024 (ltS1baa1a_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_119 <|
  hr
private theorem ltS1baa1a_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      7341 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      6645 1024 (ltS1baa1a_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_179 <|
  hr
private theorem ltS1baa1a_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      8957 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      7341 1024 (ltS1baa1a_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_239 <|
  hr
private theorem ltS1baa1a_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      21117 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      8957 1024 (ltS1baa1a_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_299 <|
  hr
private theorem ltS1baa1a_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      21117 1024 ltS1baa1a_sp4_boxes_c5 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp4_329 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1baa1a_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      4 70 1
      5 1 ltS1baa1a_sp4_boxes = true :=
  ltS1baa1a_sp4_ok_s0 <|
  ltS1baa1a_sp4_ok_s1 <|
  ltS1baa1a_sp4_ok_s2 <|
  ltS1baa1a_sp4_ok_s3 <|
  ltS1baa1a_sp4_ok_s4 <|
  ltS1baa1a_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
