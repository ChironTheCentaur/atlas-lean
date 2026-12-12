/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Core

/-!
# Single Spin Chunk 3 for `[0.5051, 0.505325] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS25` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS25_sp8_0 :
    ltS25_boxOk 8 ⟨9216, 9217, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_1 :
    ltS25_boxOk 8 ⟨9217, 9218, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_2 :
    ltS25_boxOk 8 ⟨9218, 9219, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_3 :
    ltS25_boxOk 8 ⟨9219, 9220, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_4 :
    ltS25_boxOk 8 ⟨9220, 9221, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_5 :
    ltS25_boxOk 8 ⟨9221, 9222, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_6 :
    ltS25_boxOk 8 ⟨9222, 9223, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_7 :
    ltS25_boxOk 8 ⟨9223, 9224, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_8 :
    ltS25_boxOk 8 ⟨9224, 9225, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_9 :
    ltS25_boxOk 8 ⟨9225, 9226, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_10 :
    ltS25_boxOk 8 ⟨9226, 9227, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_11 :
    ltS25_boxOk 8 ⟨9227, 9229, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_12 :
    ltS25_boxOk 8 ⟨9229, 9231, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_13 :
    ltS25_boxOk 8 ⟨9231, 9233, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_14 :
    ltS25_boxOk 8 ⟨9233, 9235, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_15 :
    ltS25_boxOk 8 ⟨9235, 9237, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_16 :
    ltS25_boxOk 8 ⟨9237, 9239, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_17 :
    ltS25_boxOk 8 ⟨9239, 9241, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_18 :
    ltS25_boxOk 8 ⟨9241, 9243, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_19 :
    ltS25_boxOk 8 ⟨9243, 9245, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_20 :
    ltS25_boxOk 8 ⟨9245, 9247, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_21 :
    ltS25_boxOk 8 ⟨9247, 9251, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_22 :
    ltS25_boxOk 8 ⟨9251, 9255, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_23 :
    ltS25_boxOk 8 ⟨9255, 9259, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_24 :
    ltS25_boxOk 8 ⟨9259, 9263, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_25 :
    ltS25_boxOk 8 ⟨9263, 9267, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_26 :
    ltS25_boxOk 8 ⟨9267, 9271, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_27 :
    ltS25_boxOk 8 ⟨9271, 9275, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_28 :
    ltS25_boxOk 8 ⟨9275, 9279, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_29 :
    ltS25_boxOk 8 ⟨9279, 9283, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_30 :
    ltS25_boxOk 8 ⟨9283, 9287, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_31 :
    ltS25_boxOk 8 ⟨9287, 9291, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_32 :
    ltS25_boxOk 8 ⟨9291, 9295, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_33 :
    ltS25_boxOk 8 ⟨9295, 9303, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_34 :
    ltS25_boxOk 8 ⟨9303, 9311, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_35 :
    ltS25_boxOk 8 ⟨9311, 9319, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_36 :
    ltS25_boxOk 8 ⟨9319, 9327, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_37 :
    ltS25_boxOk 8 ⟨9327, 9335, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_38 :
    ltS25_boxOk 8 ⟨9335, 9343, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_39 :
    ltS25_boxOk 8 ⟨9343, 9351, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_40 :
    ltS25_boxOk 8 ⟨9351, 9359, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_41 :
    ltS25_boxOk 8 ⟨9359, 9367, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_42 :
    ltS25_boxOk 8 ⟨9367, 9375, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_43 :
    ltS25_boxOk 8 ⟨9375, 9383, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_44 :
    ltS25_boxOk 8 ⟨9383, 9391, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_45 :
    ltS25_boxOk 8 ⟨9391, 9399, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_46 :
    ltS25_boxOk 8 ⟨9399, 9407, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_47 :
    ltS25_boxOk 8 ⟨9407, 9415, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_48 :
    ltS25_boxOk 8 ⟨9415, 9423, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_49 :
    ltS25_boxOk 8 ⟨9423, 9431, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_50 :
    ltS25_boxOk 8 ⟨9431, 9439, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_51 :
    ltS25_boxOk 8 ⟨9439, 9447, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_52 :
    ltS25_boxOk 8 ⟨9447, 9455, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_53 :
    ltS25_boxOk 8 ⟨9455, 9471, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_54 :
    ltS25_boxOk 8 ⟨9471, 9487, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_55 :
    ltS25_boxOk 8 ⟨9487, 9503, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_56 :
    ltS25_boxOk 8 ⟨9503, 9519, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_57 :
    ltS25_boxOk 8 ⟨9519, 9535, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_58 :
    ltS25_boxOk 8 ⟨9535, 9551, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_59 :
    ltS25_boxOk 8 ⟨9551, 9567, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_60 :
    ltS25_boxOk 8 ⟨9567, 9583, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_61 :
    ltS25_boxOk 8 ⟨9583, 9599, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_62 :
    ltS25_boxOk 8 ⟨9599, 9615, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_63 :
    ltS25_boxOk 8 ⟨9615, 9631, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_64 :
    ltS25_boxOk 8 ⟨9631, 9647, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_65 :
    ltS25_boxOk 8 ⟨9647, 9663, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_66 :
    ltS25_boxOk 8 ⟨9663, 9679, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_67 :
    ltS25_boxOk 8 ⟨9679, 9695, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_68 :
    ltS25_boxOk 8 ⟨9695, 9711, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_69 :
    ltS25_boxOk 8 ⟨9711, 9727, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_70 :
    ltS25_boxOk 8 ⟨9727, 9743, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_71 :
    ltS25_boxOk 8 ⟨9743, 9759, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_72 :
    ltS25_boxOk 8 ⟨9759, 9775, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_73 :
    ltS25_boxOk 8 ⟨9775, 9791, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_74 :
    ltS25_boxOk 8 ⟨9791, 9807, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_75 :
    ltS25_boxOk 8 ⟨9807, 9823, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_76 :
    ltS25_boxOk 8 ⟨9823, 9839, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_77 :
    ltS25_boxOk 8 ⟨9839, 9855, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_78 :
    ltS25_boxOk 8 ⟨9855, 9871, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_79 :
    ltS25_boxOk 8 ⟨9871, 9887, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_80 :
    ltS25_boxOk 8 ⟨9887, 9903, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_81 :
    ltS25_boxOk 8 ⟨9903, 9919, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_82 :
    ltS25_boxOk 8 ⟨9919, 9935, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_83 :
    ltS25_boxOk 8 ⟨9935, 9951, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_84 :
    ltS25_boxOk 8 ⟨9951, 9967, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_85 :
    ltS25_boxOk 8 ⟨9967, 9983, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_86 :
    ltS25_boxOk 8 ⟨9983, 9999, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_87 :
    ltS25_boxOk 8 ⟨9999, 10015, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_88 :
    ltS25_boxOk 8 ⟨10015, 10031, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_89 :
    ltS25_boxOk 8 ⟨10031, 10047, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_90 :
    ltS25_boxOk 8 ⟨10047, 10063, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_91 :
    ltS25_boxOk 8 ⟨10063, 10079, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_92 :
    ltS25_boxOk 8 ⟨10079, 10095, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_93 :
    ltS25_boxOk 8 ⟨10095, 10111, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_94 :
    ltS25_boxOk 8 ⟨10111, 10127, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_95 :
    ltS25_boxOk 8 ⟨10127, 10143, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_96 :
    ltS25_boxOk 8 ⟨10143, 10159, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_97 :
    ltS25_boxOk 8 ⟨10159, 10175, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_98 :
    ltS25_boxOk 8 ⟨10175, 10191, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_99 :
    ltS25_boxOk 8 ⟨10191, 10207, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_100 :
    ltS25_boxOk 8 ⟨10207, 10223, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_101 :
    ltS25_boxOk 8 ⟨10223, 10239, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_102 :
    ltS25_boxOk 8 ⟨10239, 10255, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_103 :
    ltS25_boxOk 8 ⟨10255, 10271, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_104 :
    ltS25_boxOk 8 ⟨10271, 10287, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_105 :
    ltS25_boxOk 8 ⟨10287, 10303, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_106 :
    ltS25_boxOk 8 ⟨10303, 10319, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_107 :
    ltS25_boxOk 8 ⟨10319, 10335, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_108 :
    ltS25_boxOk 8 ⟨10335, 10351, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_109 :
    ltS25_boxOk 8 ⟨10351, 10367, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_110 :
    ltS25_boxOk 8 ⟨10367, 10383, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_111 :
    ltS25_boxOk 8 ⟨10383, 10399, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_112 :
    ltS25_boxOk 8 ⟨10399, 10415, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_113 :
    ltS25_boxOk 8 ⟨10415, 10431, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_114 :
    ltS25_boxOk 8 ⟨10431, 10447, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_115 :
    ltS25_boxOk 8 ⟨10447, 10463, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_116 :
    ltS25_boxOk 8 ⟨10463, 10479, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_117 :
    ltS25_boxOk 8 ⟨10479, 10495, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_118 :
    ltS25_boxOk 8 ⟨10495, 10511, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_119 :
    ltS25_boxOk 8 ⟨10511, 10527, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_120 :
    ltS25_boxOk 8 ⟨10527, 10543, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_121 :
    ltS25_boxOk 8 ⟨10543, 10559, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_122 :
    ltS25_boxOk 8 ⟨10559, 10575, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_123 :
    ltS25_boxOk 8 ⟨10575, 10591, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_124 :
    ltS25_boxOk 8 ⟨10591, 10607, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_125 :
    ltS25_boxOk 8 ⟨10607, 10623, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_126 :
    ltS25_boxOk 8 ⟨10623, 10639, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_127 :
    ltS25_boxOk 8 ⟨10639, 10655, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_128 :
    ltS25_boxOk 8 ⟨10655, 10671, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_129 :
    ltS25_boxOk 8 ⟨10671, 10687, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_130 :
    ltS25_boxOk 8 ⟨10687, 10703, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_131 :
    ltS25_boxOk 8 ⟨10703, 10719, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_132 :
    ltS25_boxOk 8 ⟨10719, 10735, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_133 :
    ltS25_boxOk 8 ⟨10735, 10751, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_134 :
    ltS25_boxOk 8 ⟨10751, 10767, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_135 :
    ltS25_boxOk 8 ⟨10767, 10783, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_136 :
    ltS25_boxOk 8 ⟨10783, 10799, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_137 :
    ltS25_boxOk 8 ⟨10799, 10815, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_138 :
    ltS25_boxOk 8 ⟨10815, 10831, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_139 :
    ltS25_boxOk 8 ⟨10831, 10847, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_140 :
    ltS25_boxOk 8 ⟨10847, 10863, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_141 :
    ltS25_boxOk 8 ⟨10863, 10879, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_142 :
    ltS25_boxOk 8 ⟨10879, 10895, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_143 :
    ltS25_boxOk 8 ⟨10895, 10903, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_144 :
    ltS25_boxOk 8 ⟨10903, 10911, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_145 :
    ltS25_boxOk 8 ⟨10911, 10919, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_146 :
    ltS25_boxOk 8 ⟨10919, 10927, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_147 :
    ltS25_boxOk 8 ⟨10927, 10935, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_148 :
    ltS25_boxOk 8 ⟨10935, 10943, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_149 :
    ltS25_boxOk 8 ⟨10943, 10951, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_150 :
    ltS25_boxOk 8 ⟨10951, 10959, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_151 :
    ltS25_boxOk 8 ⟨10959, 10967, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_152 :
    ltS25_boxOk 8 ⟨10967, 10975, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_153 :
    ltS25_boxOk 8 ⟨10975, 10983, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_154 :
    ltS25_boxOk 8 ⟨10983, 10991, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_155 :
    ltS25_boxOk 8 ⟨10991, 10999, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_156 :
    ltS25_boxOk 8 ⟨10999, 11007, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_157 :
    ltS25_boxOk 8 ⟨11007, 11015, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_158 :
    ltS25_boxOk 8 ⟨11015, 11023, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_159 :
    ltS25_boxOk 8 ⟨11023, 11031, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_160 :
    ltS25_boxOk 8 ⟨11031, 11039, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_161 :
    ltS25_boxOk 8 ⟨11039, 11047, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_162 :
    ltS25_boxOk 8 ⟨11047, 11055, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_163 :
    ltS25_boxOk 8 ⟨11055, 11063, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_164 :
    ltS25_boxOk 8 ⟨11063, 11071, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_165 :
    ltS25_boxOk 8 ⟨11071, 11079, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_166 :
    ltS25_boxOk 8 ⟨11079, 11087, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_167 :
    ltS25_boxOk 8 ⟨11087, 11095, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_168 :
    ltS25_boxOk 8 ⟨11095, 11103, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_169 :
    ltS25_boxOk 8 ⟨11103, 11111, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_170 :
    ltS25_boxOk 8 ⟨11111, 11119, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_171 :
    ltS25_boxOk 8 ⟨11119, 11127, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_172 :
    ltS25_boxOk 8 ⟨11127, 11135, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_173 :
    ltS25_boxOk 8 ⟨11135, 11143, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_174 :
    ltS25_boxOk 8 ⟨11143, 11151, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_175 :
    ltS25_boxOk 8 ⟨11151, 11159, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_176 :
    ltS25_boxOk 8 ⟨11159, 11163, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_177 :
    ltS25_boxOk 8 ⟨11163, 11167, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_178 :
    ltS25_boxOk 8 ⟨11167, 11171, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_179 :
    ltS25_boxOk 8 ⟨11171, 11175, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_180 :
    ltS25_boxOk 8 ⟨11175, 11179, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_181 :
    ltS25_boxOk 8 ⟨11179, 11183, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_182 :
    ltS25_boxOk 8 ⟨11183, 11187, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_183 :
    ltS25_boxOk 8 ⟨11187, 11191, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_184 :
    ltS25_boxOk 8 ⟨11191, 11195, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_185 :
    ltS25_boxOk 8 ⟨11195, 11199, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_186 :
    ltS25_boxOk 8 ⟨11199, 11203, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_187 :
    ltS25_boxOk 8 ⟨11203, 11207, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_188 :
    ltS25_boxOk 8 ⟨11207, 11211, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_189 :
    ltS25_boxOk 8 ⟨11211, 11215, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_190 :
    ltS25_boxOk 8 ⟨11215, 11219, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_191 :
    ltS25_boxOk 8 ⟨11219, 11223, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_192 :
    ltS25_boxOk 8 ⟨11223, 11227, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_193 :
    ltS25_boxOk 8 ⟨11227, 11231, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_194 :
    ltS25_boxOk 8 ⟨11231, 11235, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_195 :
    ltS25_boxOk 8 ⟨11235, 11239, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_196 :
    ltS25_boxOk 8 ⟨11239, 11243, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_197 :
    ltS25_boxOk 8 ⟨11243, 11247, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_198 :
    ltS25_boxOk 8 ⟨11247, 11251, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_199 :
    ltS25_boxOk 8 ⟨11251, 11255, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_200 :
    ltS25_boxOk 8 ⟨11255, 11259, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_201 :
    ltS25_boxOk 8 ⟨11259, 11263, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_202 :
    ltS25_boxOk 8 ⟨11263, 11267, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_203 :
    ltS25_boxOk 8 ⟨11267, 11271, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_204 :
    ltS25_boxOk 8 ⟨11271, 11275, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_205 :
    ltS25_boxOk 8 ⟨11275, 11279, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_206 :
    ltS25_boxOk 8 ⟨11279, 11283, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_207 :
    ltS25_boxOk 8 ⟨11283, 11287, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_208 :
    ltS25_boxOk 8 ⟨11287, 11295, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_209 :
    ltS25_boxOk 8 ⟨11295, 11303, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_210 :
    ltS25_boxOk 8 ⟨11303, 11311, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_211 :
    ltS25_boxOk 8 ⟨11311, 11319, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_212 :
    ltS25_boxOk 8 ⟨11319, 11327, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_213 :
    ltS25_boxOk 8 ⟨11327, 11335, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_214 :
    ltS25_boxOk 8 ⟨11335, 11343, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_215 :
    ltS25_boxOk 8 ⟨11343, 11351, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_216 :
    ltS25_boxOk 8 ⟨11351, 11359, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_217 :
    ltS25_boxOk 8 ⟨11359, 11367, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_218 :
    ltS25_boxOk 8 ⟨11367, 11375, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_219 :
    ltS25_boxOk 8 ⟨11375, 11383, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_220 :
    ltS25_boxOk 8 ⟨11383, 11391, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_221 :
    ltS25_boxOk 8 ⟨11391, 11399, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_222 :
    ltS25_boxOk 8 ⟨11399, 11407, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_223 :
    ltS25_boxOk 8 ⟨11407, 11415, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_224 :
    ltS25_boxOk 8 ⟨11415, 11423, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_225 :
    ltS25_boxOk 8 ⟨11423, 11431, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_226 :
    ltS25_boxOk 8 ⟨11431, 11439, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_227 :
    ltS25_boxOk 8 ⟨11439, 11447, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_228 :
    ltS25_boxOk 8 ⟨11447, 11455, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_229 :
    ltS25_boxOk 8 ⟨11455, 11463, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_230 :
    ltS25_boxOk 8 ⟨11463, 11471, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_231 :
    ltS25_boxOk 8 ⟨11471, 11479, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_232 :
    ltS25_boxOk 8 ⟨11479, 11487, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_233 :
    ltS25_boxOk 8 ⟨11487, 11495, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_234 :
    ltS25_boxOk 8 ⟨11495, 11503, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_235 :
    ltS25_boxOk 8 ⟨11503, 11519, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_236 :
    ltS25_boxOk 8 ⟨11519, 11535, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_237 :
    ltS25_boxOk 8 ⟨11535, 11551, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_238 :
    ltS25_boxOk 8 ⟨11551, 11567, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_239 :
    ltS25_boxOk 8 ⟨11567, 11583, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_240 :
    ltS25_boxOk 8 ⟨11583, 11599, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_241 :
    ltS25_boxOk 8 ⟨11599, 11615, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_242 :
    ltS25_boxOk 8 ⟨11615, 11631, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_243 :
    ltS25_boxOk 8 ⟨11631, 11647, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_244 :
    ltS25_boxOk 8 ⟨11647, 11663, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_245 :
    ltS25_boxOk 8 ⟨11663, 11679, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_246 :
    ltS25_boxOk 8 ⟨11679, 11695, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_247 :
    ltS25_boxOk 8 ⟨11695, 11711, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_248 :
    ltS25_boxOk 8 ⟨11711, 11727, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_249 :
    ltS25_boxOk 8 ⟨11727, 11743, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_250 :
    ltS25_boxOk 8 ⟨11743, 11759, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_251 :
    ltS25_boxOk 8 ⟨11759, 11775, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_252 :
    ltS25_boxOk 8 ⟨11775, 11791, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_253 :
    ltS25_boxOk 8 ⟨11791, 11807, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_254 :
    ltS25_boxOk 8 ⟨11807, 11823, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_255 :
    ltS25_boxOk 8 ⟨11823, 11839, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_256 :
    ltS25_boxOk 8 ⟨11839, 11855, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_257 :
    ltS25_boxOk 8 ⟨11855, 11871, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_258 :
    ltS25_boxOk 8 ⟨11871, 11887, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_259 :
    ltS25_boxOk 8 ⟨11887, 11903, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_260 :
    ltS25_boxOk 8 ⟨11903, 11919, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_261 :
    ltS25_boxOk 8 ⟨11919, 11935, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_262 :
    ltS25_boxOk 8 ⟨11935, 11951, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_263 :
    ltS25_boxOk 8 ⟨11951, 11967, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_264 :
    ltS25_boxOk 8 ⟨11967, 11999, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_265 :
    ltS25_boxOk 8 ⟨11999, 12031, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_266 :
    ltS25_boxOk 8 ⟨12031, 12063, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_267 :
    ltS25_boxOk 8 ⟨12063, 12095, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_268 :
    ltS25_boxOk 8 ⟨12095, 12127, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_269 :
    ltS25_boxOk 8 ⟨12127, 12159, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_270 :
    ltS25_boxOk 8 ⟨12159, 12191, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_271 :
    ltS25_boxOk 8 ⟨12191, 12223, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_272 :
    ltS25_boxOk 8 ⟨12223, 12255, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_273 :
    ltS25_boxOk 8 ⟨12255, 12287, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_274 :
    ltS25_boxOk 8 ⟨12287, 12319, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_275 :
    ltS25_boxOk 8 ⟨12319, 12351, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_276 :
    ltS25_boxOk 8 ⟨12351, 12383, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_277 :
    ltS25_boxOk 8 ⟨12383, 12415, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_278 :
    ltS25_boxOk 8 ⟨12415, 12447, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_279 :
    ltS25_boxOk 8 ⟨12447, 12479, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_280 :
    ltS25_boxOk 8 ⟨12479, 12511, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_281 :
    ltS25_boxOk 8 ⟨12511, 12543, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_282 :
    ltS25_boxOk 8 ⟨12543, 12575, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_283 :
    ltS25_boxOk 8 ⟨12575, 12607, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_284 :
    ltS25_boxOk 8 ⟨12607, 12639, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_285 :
    ltS25_boxOk 8 ⟨12639, 12671, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_286 :
    ltS25_boxOk 8 ⟨12671, 12703, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_287 :
    ltS25_boxOk 8 ⟨12703, 12735, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_288 :
    ltS25_boxOk 8 ⟨12735, 12767, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_289 :
    ltS25_boxOk 8 ⟨12767, 12799, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_290 :
    ltS25_boxOk 8 ⟨12799, 12831, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_291 :
    ltS25_boxOk 8 ⟨12831, 12863, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_292 :
    ltS25_boxOk 8 ⟨12863, 12895, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_293 :
    ltS25_boxOk 8 ⟨12895, 12927, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_294 :
    ltS25_boxOk 8 ⟨12927, 12959, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_295 :
    ltS25_boxOk 8 ⟨12959, 12991, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_296 :
    ltS25_boxOk 8 ⟨12991, 13023, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_297 :
    ltS25_boxOk 8 ⟨13023, 13087, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_298 :
    ltS25_boxOk 8 ⟨13087, 13151, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_299 :
    ltS25_boxOk 8 ⟨13151, 13215, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_300 :
    ltS25_boxOk 8 ⟨13215, 13279, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_301 :
    ltS25_boxOk 8 ⟨13279, 13343, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_302 :
    ltS25_boxOk 8 ⟨13343, 13407, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_303 :
    ltS25_boxOk 8 ⟨13407, 13471, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_304 :
    ltS25_boxOk 8 ⟨13471, 13535, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_305 :
    ltS25_boxOk 8 ⟨13535, 13599, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_306 :
    ltS25_boxOk 8 ⟨13599, 13663, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_307 :
    ltS25_boxOk 8 ⟨13663, 13727, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_308 :
    ltS25_boxOk 8 ⟨13727, 13791, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_309 :
    ltS25_boxOk 8 ⟨13791, 13855, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_310 :
    ltS25_boxOk 8 ⟨13855, 13919, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_311 :
    ltS25_boxOk 8 ⟨13919, 13983, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_312 :
    ltS25_boxOk 8 ⟨13983, 14047, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_313 :
    ltS25_boxOk 8 ⟨14047, 14111, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_314 :
    ltS25_boxOk 8 ⟨14111, 14175, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_315 :
    ltS25_boxOk 8 ⟨14175, 14239, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_316 :
    ltS25_boxOk 8 ⟨14239, 14303, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_317 :
    ltS25_boxOk 8 ⟨14303, 14367, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_318 :
    ltS25_boxOk 8 ⟨14367, 14431, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_319 :
    ltS25_boxOk 8 ⟨14431, 14495, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_320 :
    ltS25_boxOk 8 ⟨14495, 14559, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_321 :
    ltS25_boxOk 8 ⟨14559, 14623, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_322 :
    ltS25_boxOk 8 ⟨14623, 14687, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_323 :
    ltS25_boxOk 8 ⟨14687, 14751, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_324 :
    ltS25_boxOk 8 ⟨14751, 14815, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_325 :
    ltS25_boxOk 8 ⟨14815, 14879, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_326 :
    ltS25_boxOk 8 ⟨14879, 14943, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_327 :
    ltS25_boxOk 8 ⟨14943, 15007, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_328 :
    ltS25_boxOk 8 ⟨15007, 15071, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_329 :
    ltS25_boxOk 8 ⟨15071, 15135, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_330 :
    ltS25_boxOk 8 ⟨15135, 15263, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_331 :
    ltS25_boxOk 8 ⟨15263, 15391, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_332 :
    ltS25_boxOk 8 ⟨15391, 15519, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_333 :
    ltS25_boxOk 8 ⟨15519, 15647, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_334 :
    ltS25_boxOk 8 ⟨15647, 15775, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_335 :
    ltS25_boxOk 8 ⟨15775, 15903, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_336 :
    ltS25_boxOk 8 ⟨15903, 16031, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_337 :
    ltS25_boxOk 8 ⟨16031, 16159, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_338 :
    ltS25_boxOk 8 ⟨16159, 16287, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_339 :
    ltS25_boxOk 8 ⟨16287, 16415, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_340 :
    ltS25_boxOk 8 ⟨16415, 16543, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_341 :
    ltS25_boxOk 8 ⟨16543, 16671, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_342 :
    ltS25_boxOk 8 ⟨16671, 16799, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_343 :
    ltS25_boxOk 8 ⟨16799, 16927, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_344 :
    ltS25_boxOk 8 ⟨16927, 17055, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_345 :
    ltS25_boxOk 8 ⟨17055, 17183, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_346 :
    ltS25_boxOk 8 ⟨17183, 17311, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_347 :
    ltS25_boxOk 8 ⟨17311, 17439, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_348 :
    ltS25_boxOk 8 ⟨17439, 17567, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_349 :
    ltS25_boxOk 8 ⟨17567, 17695, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_350 :
    ltS25_boxOk 8 ⟨17695, 17823, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_351 :
    ltS25_boxOk 8 ⟨17823, 17951, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_352 :
    ltS25_boxOk 8 ⟨17951, 18079, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_353 :
    ltS25_boxOk 8 ⟨18079, 18207, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_354 :
    ltS25_boxOk 8 ⟨18207, 18335, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_355 :
    ltS25_boxOk 8 ⟨18335, 18463, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_356 :
    ltS25_boxOk 8 ⟨18463, 18591, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_357 :
    ltS25_boxOk 8 ⟨18591, 18719, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_358 :
    ltS25_boxOk 8 ⟨18719, 18975, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_359 :
    ltS25_boxOk 8 ⟨18975, 19231, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_360 :
    ltS25_boxOk 8 ⟨19231, 19487, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_361 :
    ltS25_boxOk 8 ⟨19487, 19743, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_362 :
    ltS25_boxOk 8 ⟨19743, 19999, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_363 :
    ltS25_boxOk 8 ⟨19999, 20255, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_364 :
    ltS25_boxOk 8 ⟨20255, 20511, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_365 :
    ltS25_boxOk 8 ⟨20511, 20767, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_366 :
    ltS25_boxOk 8 ⟨20767, 21023, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_367 :
    ltS25_boxOk 8 ⟨21023, 21279, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_368 :
    ltS25_boxOk 8 ⟨21279, 21535, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_369 :
    ltS25_boxOk 8 ⟨21535, 21791, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_370 :
    ltS25_boxOk 8 ⟨21791, 22047, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_371 :
    ltS25_boxOk 8 ⟨22047, 22303, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_372 :
    ltS25_boxOk 8 ⟨22303, 22559, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_373 :
    ltS25_boxOk 8 ⟨22559, 22815, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_374 :
    ltS25_boxOk 8 ⟨22815, 23071, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_375 :
    ltS25_boxOk 8 ⟨23071, 23327, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_376 :
    ltS25_boxOk 8 ⟨23327, 23583, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_377 :
    ltS25_boxOk 8 ⟨23583, 23839, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_378 :
    ltS25_boxOk 8 ⟨23839, 24095, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_379 :
    ltS25_boxOk 8 ⟨24095, 24351, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_380 :
    ltS25_boxOk 8 ⟨24351, 24607, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_381 :
    ltS25_boxOk 8 ⟨24607, 25119, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_382 :
    ltS25_boxOk 8 ⟨25119, 25631, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_383 :
    ltS25_boxOk 8 ⟨25631, 26143, 1024, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_384 :
    ltS25_boxOk 8 ⟨26143, 26655, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_385 :
    ltS25_boxOk 8 ⟨26655, 27167, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_386 :
    ltS25_boxOk 8 ⟨27167, 27679, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_387 :
    ltS25_boxOk 8 ⟨27679, 28191, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_388 :
    ltS25_boxOk 8 ⟨28191, 28703, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_389 :
    ltS25_boxOk 8 ⟨28703, 29215, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_390 :
    ltS25_boxOk 8 ⟨29215, 29727, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_391 :
    ltS25_boxOk 8 ⟨29727, 30239, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_392 :
    ltS25_boxOk 8 ⟨30239, 30751, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_393 :
    ltS25_boxOk 8 ⟨30751, 31263, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_394 :
    ltS25_boxOk 8 ⟨31263, 31775, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_395 :
    ltS25_boxOk 8 ⟨31775, 32287, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_396 :
    ltS25_boxOk 8 ⟨32287, 32799, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_397 :
    ltS25_boxOk 8 ⟨32799, 33311, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_398 :
    ltS25_boxOk 8 ⟨33311, 33823, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_399 :
    ltS25_boxOk 8 ⟨33823, 34335, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_400 :
    ltS25_boxOk 8 ⟨34335, 34847, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_401 :
    ltS25_boxOk 8 ⟨34847, 35359, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_402 :
    ltS25_boxOk 8 ⟨35359, 36383, 1024, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_403 :
    ltS25_boxOk 8 ⟨36383, 37407, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_404 :
    ltS25_boxOk 8 ⟨37407, 38431, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_405 :
    ltS25_boxOk 8 ⟨38431, 39455, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_406 :
    ltS25_boxOk 8 ⟨39455, 40479, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_407 :
    ltS25_boxOk 8 ⟨40479, 41503, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_408 :
    ltS25_boxOk 8 ⟨41503, 42527, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_409 :
    ltS25_boxOk 8 ⟨42527, 43551, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_410 :
    ltS25_boxOk 8 ⟨43551, 44575, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_411 :
    ltS25_boxOk 8 ⟨44575, 45599, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_412 :
    ltS25_boxOk 8 ⟨45599, 46623, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_413 :
    ltS25_boxOk 8 ⟨46623, 47647, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_414 :
    ltS25_boxOk 8 ⟨47647, 48671, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_415 :
    ltS25_boxOk 8 ⟨48671, 49695, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_416 :
    ltS25_boxOk 8 ⟨49695, 50719, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_417 :
    ltS25_boxOk 8 ⟨50719, 51743, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_418 :
    ltS25_boxOk 8 ⟨51743, 52767, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_419 :
    ltS25_boxOk 8 ⟨52767, 53791, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_420 :
    ltS25_boxOk 8 ⟨53791, 54815, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_421 :
    ltS25_boxOk 8 ⟨54815, 55839, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_422 :
    ltS25_boxOk 8 ⟨55839, 56863, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_423 :
    ltS25_boxOk 8 ⟨56863, 58911, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_424 :
    ltS25_boxOk 8 ⟨117822, 120351, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_425 :
    ltS25_boxOk 8 ⟨120351, 122880, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS25_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      9567 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      9 1 (ltS25_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_59 <|
  hr
private theorem ltS25_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      10527 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      9567 1024 (ltS25_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_119 <|
  hr
private theorem ltS25_sp8_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      11175 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      10527 1024 (ltS25_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_179 <|
  hr
private theorem ltS25_sp8_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      11583 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      11175 1024 (ltS25_sp8_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_239 <|
  hr
private theorem ltS25_sp8_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      13215 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      11583 1024 (ltS25_sp8_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_299 <|
  hr
private theorem ltS25_sp8_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      19231 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      13215 1024 (ltS25_sp8_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_359 <|
  hr
private theorem ltS25_sp8_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      53791 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      19231 1024 (ltS25_sp8_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_419 <|
  hr
private theorem ltS25_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      53791 1024 ltS25_sp8_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp8_425 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS25_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      8 60 1
      9 1 ltS25_sp8_boxes = true :=
  ltS25_sp8_ok_s0 <|
  ltS25_sp8_ok_s1 <|
  ltS25_sp8_ok_s2 <|
  ltS25_sp8_ok_s3 <|
  ltS25_sp8_ok_s4 <|
  ltS25_sp8_ok_s5 <|
  ltS25_sp8_ok_s6 <|
  ltS25_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
