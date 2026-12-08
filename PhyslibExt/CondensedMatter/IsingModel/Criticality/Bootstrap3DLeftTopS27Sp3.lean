/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS27Core

/-!
# Single Spin Chunk 3 for `[0.505550, 0.505700] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS27` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS27_sp8_0 :
    ltS27_boxOk 8 ⟨9216, 9217, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_1 :
    ltS27_boxOk 8 ⟨9217, 9218, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_2 :
    ltS27_boxOk 8 ⟨9218, 9219, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_3 :
    ltS27_boxOk 8 ⟨9219, 9220, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_4 :
    ltS27_boxOk 8 ⟨9220, 9221, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_5 :
    ltS27_boxOk 8 ⟨9221, 9222, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_6 :
    ltS27_boxOk 8 ⟨9222, 9223, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_7 :
    ltS27_boxOk 8 ⟨9223, 9224, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_8 :
    ltS27_boxOk 8 ⟨9224, 9225, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_9 :
    ltS27_boxOk 8 ⟨9225, 9226, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_10 :
    ltS27_boxOk 8 ⟨9226, 9227, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_11 :
    ltS27_boxOk 8 ⟨9227, 9228, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_12 :
    ltS27_boxOk 8 ⟨9228, 9229, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_13 :
    ltS27_boxOk 8 ⟨9229, 9231, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_14 :
    ltS27_boxOk 8 ⟨9231, 9233, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_15 :
    ltS27_boxOk 8 ⟨9233, 9235, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_16 :
    ltS27_boxOk 8 ⟨9235, 9237, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_17 :
    ltS27_boxOk 8 ⟨9237, 9239, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_18 :
    ltS27_boxOk 8 ⟨9239, 9241, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_19 :
    ltS27_boxOk 8 ⟨9241, 9243, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_20 :
    ltS27_boxOk 8 ⟨9243, 9245, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_21 :
    ltS27_boxOk 8 ⟨9245, 9247, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_22 :
    ltS27_boxOk 8 ⟨9247, 9251, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_23 :
    ltS27_boxOk 8 ⟨9251, 9255, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_24 :
    ltS27_boxOk 8 ⟨9255, 9259, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_25 :
    ltS27_boxOk 8 ⟨9259, 9263, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_26 :
    ltS27_boxOk 8 ⟨9263, 9267, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_27 :
    ltS27_boxOk 8 ⟨9267, 9271, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_28 :
    ltS27_boxOk 8 ⟨9271, 9275, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_29 :
    ltS27_boxOk 8 ⟨9275, 9279, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_30 :
    ltS27_boxOk 8 ⟨9279, 9283, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_31 :
    ltS27_boxOk 8 ⟨9283, 9287, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_32 :
    ltS27_boxOk 8 ⟨9287, 9291, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_33 :
    ltS27_boxOk 8 ⟨9291, 9295, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_34 :
    ltS27_boxOk 8 ⟨9295, 9303, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_35 :
    ltS27_boxOk 8 ⟨9303, 9311, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_36 :
    ltS27_boxOk 8 ⟨9311, 9319, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_37 :
    ltS27_boxOk 8 ⟨9319, 9327, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_38 :
    ltS27_boxOk 8 ⟨9327, 9335, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_39 :
    ltS27_boxOk 8 ⟨9335, 9343, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_40 :
    ltS27_boxOk 8 ⟨9343, 9351, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_41 :
    ltS27_boxOk 8 ⟨9351, 9359, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_42 :
    ltS27_boxOk 8 ⟨9359, 9367, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_43 :
    ltS27_boxOk 8 ⟨9367, 9375, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_44 :
    ltS27_boxOk 8 ⟨9375, 9383, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_45 :
    ltS27_boxOk 8 ⟨9383, 9391, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_46 :
    ltS27_boxOk 8 ⟨9391, 9399, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_47 :
    ltS27_boxOk 8 ⟨9399, 9407, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_48 :
    ltS27_boxOk 8 ⟨9407, 9415, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_49 :
    ltS27_boxOk 8 ⟨9415, 9423, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_50 :
    ltS27_boxOk 8 ⟨9423, 9431, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_51 :
    ltS27_boxOk 8 ⟨9431, 9439, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_52 :
    ltS27_boxOk 8 ⟨9439, 9447, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_53 :
    ltS27_boxOk 8 ⟨9447, 9455, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_54 :
    ltS27_boxOk 8 ⟨9455, 9471, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_55 :
    ltS27_boxOk 8 ⟨9471, 9487, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_56 :
    ltS27_boxOk 8 ⟨9487, 9503, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_57 :
    ltS27_boxOk 8 ⟨9503, 9519, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_58 :
    ltS27_boxOk 8 ⟨9519, 9535, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_59 :
    ltS27_boxOk 8 ⟨9535, 9551, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_60 :
    ltS27_boxOk 8 ⟨9551, 9567, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_61 :
    ltS27_boxOk 8 ⟨9567, 9583, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_62 :
    ltS27_boxOk 8 ⟨9583, 9599, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_63 :
    ltS27_boxOk 8 ⟨9599, 9615, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_64 :
    ltS27_boxOk 8 ⟨9615, 9631, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_65 :
    ltS27_boxOk 8 ⟨9631, 9647, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_66 :
    ltS27_boxOk 8 ⟨9647, 9663, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_67 :
    ltS27_boxOk 8 ⟨9663, 9679, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_68 :
    ltS27_boxOk 8 ⟨9679, 9695, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_69 :
    ltS27_boxOk 8 ⟨9695, 9711, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_70 :
    ltS27_boxOk 8 ⟨9711, 9727, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_71 :
    ltS27_boxOk 8 ⟨9727, 9743, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_72 :
    ltS27_boxOk 8 ⟨9743, 9759, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_73 :
    ltS27_boxOk 8 ⟨9759, 9775, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_74 :
    ltS27_boxOk 8 ⟨9775, 9791, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_75 :
    ltS27_boxOk 8 ⟨9791, 9807, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_76 :
    ltS27_boxOk 8 ⟨9807, 9823, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_77 :
    ltS27_boxOk 8 ⟨9823, 9839, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_78 :
    ltS27_boxOk 8 ⟨9839, 9855, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_79 :
    ltS27_boxOk 8 ⟨9855, 9871, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_80 :
    ltS27_boxOk 8 ⟨9871, 9887, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_81 :
    ltS27_boxOk 8 ⟨9887, 9903, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_82 :
    ltS27_boxOk 8 ⟨9903, 9919, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_83 :
    ltS27_boxOk 8 ⟨9919, 9935, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_84 :
    ltS27_boxOk 8 ⟨9935, 9951, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_85 :
    ltS27_boxOk 8 ⟨9951, 9967, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_86 :
    ltS27_boxOk 8 ⟨9967, 9983, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_87 :
    ltS27_boxOk 8 ⟨9983, 9999, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_88 :
    ltS27_boxOk 8 ⟨9999, 10015, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_89 :
    ltS27_boxOk 8 ⟨10015, 10031, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_90 :
    ltS27_boxOk 8 ⟨10031, 10047, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_91 :
    ltS27_boxOk 8 ⟨10047, 10063, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_92 :
    ltS27_boxOk 8 ⟨10063, 10079, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_93 :
    ltS27_boxOk 8 ⟨10079, 10095, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_94 :
    ltS27_boxOk 8 ⟨10095, 10111, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_95 :
    ltS27_boxOk 8 ⟨10111, 10127, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_96 :
    ltS27_boxOk 8 ⟨10127, 10143, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_97 :
    ltS27_boxOk 8 ⟨10143, 10159, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_98 :
    ltS27_boxOk 8 ⟨10159, 10175, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_99 :
    ltS27_boxOk 8 ⟨10175, 10191, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_100 :
    ltS27_boxOk 8 ⟨10191, 10207, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_101 :
    ltS27_boxOk 8 ⟨10207, 10223, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_102 :
    ltS27_boxOk 8 ⟨10223, 10239, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_103 :
    ltS27_boxOk 8 ⟨10239, 10255, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_104 :
    ltS27_boxOk 8 ⟨10255, 10271, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_105 :
    ltS27_boxOk 8 ⟨10271, 10287, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_106 :
    ltS27_boxOk 8 ⟨10287, 10303, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_107 :
    ltS27_boxOk 8 ⟨10303, 10319, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_108 :
    ltS27_boxOk 8 ⟨10319, 10335, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_109 :
    ltS27_boxOk 8 ⟨10335, 10351, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_110 :
    ltS27_boxOk 8 ⟨10351, 10367, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_111 :
    ltS27_boxOk 8 ⟨10367, 10383, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_112 :
    ltS27_boxOk 8 ⟨10383, 10399, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_113 :
    ltS27_boxOk 8 ⟨10399, 10415, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_114 :
    ltS27_boxOk 8 ⟨10415, 10431, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_115 :
    ltS27_boxOk 8 ⟨10431, 10447, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_116 :
    ltS27_boxOk 8 ⟨10447, 10463, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_117 :
    ltS27_boxOk 8 ⟨10463, 10479, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_118 :
    ltS27_boxOk 8 ⟨10479, 10495, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_119 :
    ltS27_boxOk 8 ⟨10495, 10511, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_120 :
    ltS27_boxOk 8 ⟨10511, 10527, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_121 :
    ltS27_boxOk 8 ⟨10527, 10543, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_122 :
    ltS27_boxOk 8 ⟨10543, 10559, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_123 :
    ltS27_boxOk 8 ⟨10559, 10575, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_124 :
    ltS27_boxOk 8 ⟨10575, 10591, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_125 :
    ltS27_boxOk 8 ⟨10591, 10607, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_126 :
    ltS27_boxOk 8 ⟨10607, 10623, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_127 :
    ltS27_boxOk 8 ⟨10623, 10639, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_128 :
    ltS27_boxOk 8 ⟨10639, 10655, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_129 :
    ltS27_boxOk 8 ⟨10655, 10671, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_130 :
    ltS27_boxOk 8 ⟨10671, 10687, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_131 :
    ltS27_boxOk 8 ⟨10687, 10703, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_132 :
    ltS27_boxOk 8 ⟨10703, 10719, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_133 :
    ltS27_boxOk 8 ⟨10719, 10735, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_134 :
    ltS27_boxOk 8 ⟨10735, 10751, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_135 :
    ltS27_boxOk 8 ⟨10751, 10767, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_136 :
    ltS27_boxOk 8 ⟨10767, 10783, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_137 :
    ltS27_boxOk 8 ⟨10783, 10799, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_138 :
    ltS27_boxOk 8 ⟨10799, 10815, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_139 :
    ltS27_boxOk 8 ⟨10815, 10831, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_140 :
    ltS27_boxOk 8 ⟨10831, 10847, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_141 :
    ltS27_boxOk 8 ⟨10847, 10863, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_142 :
    ltS27_boxOk 8 ⟨10863, 10879, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_143 :
    ltS27_boxOk 8 ⟨10879, 10887, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_144 :
    ltS27_boxOk 8 ⟨10887, 10895, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_145 :
    ltS27_boxOk 8 ⟨10895, 10903, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_146 :
    ltS27_boxOk 8 ⟨10903, 10911, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_147 :
    ltS27_boxOk 8 ⟨10911, 10919, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_148 :
    ltS27_boxOk 8 ⟨10919, 10927, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_149 :
    ltS27_boxOk 8 ⟨10927, 10935, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_150 :
    ltS27_boxOk 8 ⟨10935, 10943, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_151 :
    ltS27_boxOk 8 ⟨10943, 10951, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_152 :
    ltS27_boxOk 8 ⟨10951, 10959, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_153 :
    ltS27_boxOk 8 ⟨10959, 10967, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_154 :
    ltS27_boxOk 8 ⟨10967, 10975, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_155 :
    ltS27_boxOk 8 ⟨10975, 10983, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_156 :
    ltS27_boxOk 8 ⟨10983, 10991, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_157 :
    ltS27_boxOk 8 ⟨10991, 10999, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_158 :
    ltS27_boxOk 8 ⟨10999, 11007, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_159 :
    ltS27_boxOk 8 ⟨11007, 11015, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_160 :
    ltS27_boxOk 8 ⟨11015, 11023, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_161 :
    ltS27_boxOk 8 ⟨11023, 11031, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_162 :
    ltS27_boxOk 8 ⟨11031, 11039, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_163 :
    ltS27_boxOk 8 ⟨11039, 11047, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_164 :
    ltS27_boxOk 8 ⟨11047, 11055, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_165 :
    ltS27_boxOk 8 ⟨11055, 11063, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_166 :
    ltS27_boxOk 8 ⟨11063, 11071, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_167 :
    ltS27_boxOk 8 ⟨11071, 11079, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_168 :
    ltS27_boxOk 8 ⟨11079, 11087, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_169 :
    ltS27_boxOk 8 ⟨11087, 11095, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_170 :
    ltS27_boxOk 8 ⟨11095, 11103, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_171 :
    ltS27_boxOk 8 ⟨11103, 11111, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_172 :
    ltS27_boxOk 8 ⟨11111, 11119, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_173 :
    ltS27_boxOk 8 ⟨11119, 11127, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_174 :
    ltS27_boxOk 8 ⟨11127, 11135, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_175 :
    ltS27_boxOk 8 ⟨11135, 11139, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_176 :
    ltS27_boxOk 8 ⟨11139, 11143, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_177 :
    ltS27_boxOk 8 ⟨11143, 11147, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_178 :
    ltS27_boxOk 8 ⟨11147, 11151, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_179 :
    ltS27_boxOk 8 ⟨11151, 11155, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_180 :
    ltS27_boxOk 8 ⟨11155, 11159, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_181 :
    ltS27_boxOk 8 ⟨11159, 11163, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_182 :
    ltS27_boxOk 8 ⟨11163, 11167, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_183 :
    ltS27_boxOk 8 ⟨11167, 11171, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_184 :
    ltS27_boxOk 8 ⟨11171, 11175, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_185 :
    ltS27_boxOk 8 ⟨11175, 11179, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_186 :
    ltS27_boxOk 8 ⟨11179, 11183, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_187 :
    ltS27_boxOk 8 ⟨11183, 11187, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_188 :
    ltS27_boxOk 8 ⟨11187, 11191, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_189 :
    ltS27_boxOk 8 ⟨11191, 11195, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_190 :
    ltS27_boxOk 8 ⟨11195, 11199, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_191 :
    ltS27_boxOk 8 ⟨11199, 11203, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_192 :
    ltS27_boxOk 8 ⟨11203, 11207, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_193 :
    ltS27_boxOk 8 ⟨11207, 11211, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_194 :
    ltS27_boxOk 8 ⟨11211, 11215, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_195 :
    ltS27_boxOk 8 ⟨11215, 11219, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_196 :
    ltS27_boxOk 8 ⟨11219, 11223, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_197 :
    ltS27_boxOk 8 ⟨11223, 11227, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_198 :
    ltS27_boxOk 8 ⟨11227, 11231, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_199 :
    ltS27_boxOk 8 ⟨11231, 11235, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_200 :
    ltS27_boxOk 8 ⟨11235, 11239, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_201 :
    ltS27_boxOk 8 ⟨11239, 11243, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_202 :
    ltS27_boxOk 8 ⟨11243, 11247, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_203 :
    ltS27_boxOk 8 ⟨11247, 11251, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_204 :
    ltS27_boxOk 8 ⟨11251, 11255, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_205 :
    ltS27_boxOk 8 ⟨11255, 11259, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_206 :
    ltS27_boxOk 8 ⟨11259, 11263, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_207 :
    ltS27_boxOk 8 ⟨11263, 11267, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_208 :
    ltS27_boxOk 8 ⟨11267, 11271, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_209 :
    ltS27_boxOk 8 ⟨11271, 11275, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_210 :
    ltS27_boxOk 8 ⟨11275, 11279, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_211 :
    ltS27_boxOk 8 ⟨11279, 11283, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_212 :
    ltS27_boxOk 8 ⟨11283, 11287, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_213 :
    ltS27_boxOk 8 ⟨11287, 11291, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_214 :
    ltS27_boxOk 8 ⟨11291, 11295, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_215 :
    ltS27_boxOk 8 ⟨11295, 11299, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_216 :
    ltS27_boxOk 8 ⟨11299, 11303, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_217 :
    ltS27_boxOk 8 ⟨11303, 11307, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_218 :
    ltS27_boxOk 8 ⟨11307, 11311, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_219 :
    ltS27_boxOk 8 ⟨11311, 11315, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_220 :
    ltS27_boxOk 8 ⟨11315, 11323, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_221 :
    ltS27_boxOk 8 ⟨11323, 11331, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_222 :
    ltS27_boxOk 8 ⟨11331, 11339, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_223 :
    ltS27_boxOk 8 ⟨11339, 11347, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_224 :
    ltS27_boxOk 8 ⟨11347, 11355, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_225 :
    ltS27_boxOk 8 ⟨11355, 11363, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_226 :
    ltS27_boxOk 8 ⟨11363, 11371, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_227 :
    ltS27_boxOk 8 ⟨11371, 11379, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_228 :
    ltS27_boxOk 8 ⟨11379, 11387, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_229 :
    ltS27_boxOk 8 ⟨11387, 11395, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_230 :
    ltS27_boxOk 8 ⟨11395, 11403, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_231 :
    ltS27_boxOk 8 ⟨11403, 11411, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_232 :
    ltS27_boxOk 8 ⟨11411, 11419, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_233 :
    ltS27_boxOk 8 ⟨11419, 11427, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_234 :
    ltS27_boxOk 8 ⟨11427, 11435, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_235 :
    ltS27_boxOk 8 ⟨11435, 11443, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_236 :
    ltS27_boxOk 8 ⟨11443, 11451, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_237 :
    ltS27_boxOk 8 ⟨11451, 11459, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_238 :
    ltS27_boxOk 8 ⟨11459, 11467, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_239 :
    ltS27_boxOk 8 ⟨11467, 11475, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_240 :
    ltS27_boxOk 8 ⟨11475, 11483, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_241 :
    ltS27_boxOk 8 ⟨11483, 11491, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_242 :
    ltS27_boxOk 8 ⟨11491, 11499, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_243 :
    ltS27_boxOk 8 ⟨11499, 11507, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_244 :
    ltS27_boxOk 8 ⟨11507, 11515, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_245 :
    ltS27_boxOk 8 ⟨11515, 11531, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_246 :
    ltS27_boxOk 8 ⟨11531, 11547, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_247 :
    ltS27_boxOk 8 ⟨11547, 11563, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_248 :
    ltS27_boxOk 8 ⟨11563, 11579, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_249 :
    ltS27_boxOk 8 ⟨11579, 11595, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_250 :
    ltS27_boxOk 8 ⟨11595, 11611, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_251 :
    ltS27_boxOk 8 ⟨11611, 11627, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_252 :
    ltS27_boxOk 8 ⟨11627, 11643, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_253 :
    ltS27_boxOk 8 ⟨11643, 11659, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_254 :
    ltS27_boxOk 8 ⟨11659, 11675, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_255 :
    ltS27_boxOk 8 ⟨11675, 11691, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_256 :
    ltS27_boxOk 8 ⟨11691, 11707, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_257 :
    ltS27_boxOk 8 ⟨11707, 11723, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_258 :
    ltS27_boxOk 8 ⟨11723, 11739, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_259 :
    ltS27_boxOk 8 ⟨11739, 11755, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_260 :
    ltS27_boxOk 8 ⟨11755, 11771, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_261 :
    ltS27_boxOk 8 ⟨11771, 11787, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_262 :
    ltS27_boxOk 8 ⟨11787, 11803, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_263 :
    ltS27_boxOk 8 ⟨11803, 11819, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_264 :
    ltS27_boxOk 8 ⟨11819, 11835, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_265 :
    ltS27_boxOk 8 ⟨11835, 11851, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_266 :
    ltS27_boxOk 8 ⟨11851, 11867, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_267 :
    ltS27_boxOk 8 ⟨11867, 11883, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_268 :
    ltS27_boxOk 8 ⟨11883, 11899, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_269 :
    ltS27_boxOk 8 ⟨11899, 11915, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_270 :
    ltS27_boxOk 8 ⟨11915, 11931, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_271 :
    ltS27_boxOk 8 ⟨11931, 11947, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_272 :
    ltS27_boxOk 8 ⟨11947, 11963, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_273 :
    ltS27_boxOk 8 ⟨11963, 11995, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_274 :
    ltS27_boxOk 8 ⟨11995, 12027, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_275 :
    ltS27_boxOk 8 ⟨12027, 12059, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_276 :
    ltS27_boxOk 8 ⟨12059, 12091, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_277 :
    ltS27_boxOk 8 ⟨12091, 12123, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_278 :
    ltS27_boxOk 8 ⟨12123, 12155, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_279 :
    ltS27_boxOk 8 ⟨12155, 12187, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_280 :
    ltS27_boxOk 8 ⟨12187, 12219, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_281 :
    ltS27_boxOk 8 ⟨12219, 12251, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_282 :
    ltS27_boxOk 8 ⟨12251, 12283, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_283 :
    ltS27_boxOk 8 ⟨12283, 12315, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_284 :
    ltS27_boxOk 8 ⟨12315, 12347, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_285 :
    ltS27_boxOk 8 ⟨12347, 12379, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_286 :
    ltS27_boxOk 8 ⟨12379, 12411, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_287 :
    ltS27_boxOk 8 ⟨12411, 12443, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_288 :
    ltS27_boxOk 8 ⟨12443, 12475, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_289 :
    ltS27_boxOk 8 ⟨12475, 12507, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_290 :
    ltS27_boxOk 8 ⟨12507, 12539, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_291 :
    ltS27_boxOk 8 ⟨12539, 12571, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_292 :
    ltS27_boxOk 8 ⟨12571, 12603, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_293 :
    ltS27_boxOk 8 ⟨12603, 12635, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_294 :
    ltS27_boxOk 8 ⟨12635, 12667, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_295 :
    ltS27_boxOk 8 ⟨12667, 12699, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_296 :
    ltS27_boxOk 8 ⟨12699, 12731, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_297 :
    ltS27_boxOk 8 ⟨12731, 12763, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_298 :
    ltS27_boxOk 8 ⟨12763, 12795, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_299 :
    ltS27_boxOk 8 ⟨12795, 12827, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_300 :
    ltS27_boxOk 8 ⟨12827, 12859, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_301 :
    ltS27_boxOk 8 ⟨12859, 12891, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_302 :
    ltS27_boxOk 8 ⟨12891, 12923, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_303 :
    ltS27_boxOk 8 ⟨12923, 12955, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_304 :
    ltS27_boxOk 8 ⟨12955, 12987, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_305 :
    ltS27_boxOk 8 ⟨12987, 13019, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_306 :
    ltS27_boxOk 8 ⟨13019, 13083, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_307 :
    ltS27_boxOk 8 ⟨13083, 13147, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_308 :
    ltS27_boxOk 8 ⟨13147, 13211, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_309 :
    ltS27_boxOk 8 ⟨13211, 13275, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_310 :
    ltS27_boxOk 8 ⟨13275, 13339, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_311 :
    ltS27_boxOk 8 ⟨13339, 13403, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_312 :
    ltS27_boxOk 8 ⟨13403, 13467, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_313 :
    ltS27_boxOk 8 ⟨13467, 13531, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_314 :
    ltS27_boxOk 8 ⟨13531, 13595, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_315 :
    ltS27_boxOk 8 ⟨13595, 13659, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_316 :
    ltS27_boxOk 8 ⟨13659, 13723, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_317 :
    ltS27_boxOk 8 ⟨13723, 13787, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_318 :
    ltS27_boxOk 8 ⟨13787, 13851, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_319 :
    ltS27_boxOk 8 ⟨13851, 13915, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_320 :
    ltS27_boxOk 8 ⟨13915, 13979, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_321 :
    ltS27_boxOk 8 ⟨13979, 14043, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_322 :
    ltS27_boxOk 8 ⟨14043, 14107, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_323 :
    ltS27_boxOk 8 ⟨14107, 14171, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_324 :
    ltS27_boxOk 8 ⟨14171, 14235, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_325 :
    ltS27_boxOk 8 ⟨14235, 14299, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_326 :
    ltS27_boxOk 8 ⟨14299, 14363, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_327 :
    ltS27_boxOk 8 ⟨14363, 14427, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_328 :
    ltS27_boxOk 8 ⟨14427, 14491, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_329 :
    ltS27_boxOk 8 ⟨14491, 14555, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_330 :
    ltS27_boxOk 8 ⟨14555, 14619, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_331 :
    ltS27_boxOk 8 ⟨14619, 14683, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_332 :
    ltS27_boxOk 8 ⟨14683, 14747, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_333 :
    ltS27_boxOk 8 ⟨14747, 14811, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_334 :
    ltS27_boxOk 8 ⟨14811, 14875, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_335 :
    ltS27_boxOk 8 ⟨14875, 14939, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_336 :
    ltS27_boxOk 8 ⟨14939, 15003, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_337 :
    ltS27_boxOk 8 ⟨15003, 15067, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_338 :
    ltS27_boxOk 8 ⟨15067, 15131, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_339 :
    ltS27_boxOk 8 ⟨15131, 15259, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_340 :
    ltS27_boxOk 8 ⟨15259, 15387, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_341 :
    ltS27_boxOk 8 ⟨15387, 15515, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_342 :
    ltS27_boxOk 8 ⟨15515, 15643, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_343 :
    ltS27_boxOk 8 ⟨15643, 15771, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_344 :
    ltS27_boxOk 8 ⟨15771, 15899, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_345 :
    ltS27_boxOk 8 ⟨15899, 16027, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_346 :
    ltS27_boxOk 8 ⟨16027, 16155, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_347 :
    ltS27_boxOk 8 ⟨16155, 16283, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_348 :
    ltS27_boxOk 8 ⟨16283, 16411, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_349 :
    ltS27_boxOk 8 ⟨16411, 16539, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_350 :
    ltS27_boxOk 8 ⟨16539, 16667, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_351 :
    ltS27_boxOk 8 ⟨16667, 16795, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_352 :
    ltS27_boxOk 8 ⟨16795, 16923, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_353 :
    ltS27_boxOk 8 ⟨16923, 17051, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_354 :
    ltS27_boxOk 8 ⟨17051, 17179, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_355 :
    ltS27_boxOk 8 ⟨17179, 17307, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_356 :
    ltS27_boxOk 8 ⟨17307, 17435, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_357 :
    ltS27_boxOk 8 ⟨17435, 17563, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_358 :
    ltS27_boxOk 8 ⟨17563, 17691, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_359 :
    ltS27_boxOk 8 ⟨17691, 17819, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_360 :
    ltS27_boxOk 8 ⟨17819, 17947, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_361 :
    ltS27_boxOk 8 ⟨17947, 18075, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_362 :
    ltS27_boxOk 8 ⟨18075, 18203, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_363 :
    ltS27_boxOk 8 ⟨18203, 18331, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_364 :
    ltS27_boxOk 8 ⟨18331, 18459, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_365 :
    ltS27_boxOk 8 ⟨18459, 18587, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_366 :
    ltS27_boxOk 8 ⟨18587, 18715, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_367 :
    ltS27_boxOk 8 ⟨18715, 18971, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_368 :
    ltS27_boxOk 8 ⟨18971, 19227, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_369 :
    ltS27_boxOk 8 ⟨19227, 19483, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_370 :
    ltS27_boxOk 8 ⟨19483, 19739, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_371 :
    ltS27_boxOk 8 ⟨19739, 19995, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_372 :
    ltS27_boxOk 8 ⟨19995, 20251, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_373 :
    ltS27_boxOk 8 ⟨20251, 20507, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_374 :
    ltS27_boxOk 8 ⟨20507, 20763, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_375 :
    ltS27_boxOk 8 ⟨20763, 21019, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_376 :
    ltS27_boxOk 8 ⟨21019, 21275, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_377 :
    ltS27_boxOk 8 ⟨21275, 21531, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_378 :
    ltS27_boxOk 8 ⟨21531, 21787, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_379 :
    ltS27_boxOk 8 ⟨21787, 22043, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_380 :
    ltS27_boxOk 8 ⟨22043, 22299, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_381 :
    ltS27_boxOk 8 ⟨22299, 22555, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_382 :
    ltS27_boxOk 8 ⟨22555, 22811, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_383 :
    ltS27_boxOk 8 ⟨22811, 23067, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_384 :
    ltS27_boxOk 8 ⟨23067, 23323, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_385 :
    ltS27_boxOk 8 ⟨23323, 23579, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_386 :
    ltS27_boxOk 8 ⟨23579, 23835, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_387 :
    ltS27_boxOk 8 ⟨23835, 24091, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_388 :
    ltS27_boxOk 8 ⟨24091, 24347, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_389 :
    ltS27_boxOk 8 ⟨24347, 24603, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_390 :
    ltS27_boxOk 8 ⟨24603, 25115, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_391 :
    ltS27_boxOk 8 ⟨25115, 25627, 1024, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_392 :
    ltS27_boxOk 8 ⟨25627, 26139, 1024, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_393 :
    ltS27_boxOk 8 ⟨26139, 26651, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_394 :
    ltS27_boxOk 8 ⟨26651, 27163, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_395 :
    ltS27_boxOk 8 ⟨27163, 27675, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_396 :
    ltS27_boxOk 8 ⟨27675, 28187, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_397 :
    ltS27_boxOk 8 ⟨28187, 28699, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_398 :
    ltS27_boxOk 8 ⟨28699, 29211, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_399 :
    ltS27_boxOk 8 ⟨29211, 29723, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_400 :
    ltS27_boxOk 8 ⟨29723, 30235, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_401 :
    ltS27_boxOk 8 ⟨30235, 30747, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_402 :
    ltS27_boxOk 8 ⟨30747, 31259, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_403 :
    ltS27_boxOk 8 ⟨31259, 31771, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_404 :
    ltS27_boxOk 8 ⟨31771, 32283, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_405 :
    ltS27_boxOk 8 ⟨32283, 32795, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_406 :
    ltS27_boxOk 8 ⟨32795, 33307, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_407 :
    ltS27_boxOk 8 ⟨33307, 33819, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_408 :
    ltS27_boxOk 8 ⟨33819, 34331, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_409 :
    ltS27_boxOk 8 ⟨34331, 34843, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_410 :
    ltS27_boxOk 8 ⟨34843, 35355, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_411 :
    ltS27_boxOk 8 ⟨35355, 36379, 1024, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_412 :
    ltS27_boxOk 8 ⟨36379, 37403, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_413 :
    ltS27_boxOk 8 ⟨37403, 38427, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_414 :
    ltS27_boxOk 8 ⟨38427, 39451, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_415 :
    ltS27_boxOk 8 ⟨39451, 40475, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_416 :
    ltS27_boxOk 8 ⟨40475, 41499, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_417 :
    ltS27_boxOk 8 ⟨41499, 42523, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_418 :
    ltS27_boxOk 8 ⟨42523, 43547, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_419 :
    ltS27_boxOk 8 ⟨43547, 44571, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_420 :
    ltS27_boxOk 8 ⟨44571, 45595, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_421 :
    ltS27_boxOk 8 ⟨45595, 46619, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_422 :
    ltS27_boxOk 8 ⟨46619, 47643, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_423 :
    ltS27_boxOk 8 ⟨47643, 48667, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_424 :
    ltS27_boxOk 8 ⟨48667, 49691, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_425 :
    ltS27_boxOk 8 ⟨49691, 50715, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_426 :
    ltS27_boxOk 8 ⟨50715, 51739, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_427 :
    ltS27_boxOk 8 ⟨51739, 52763, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_428 :
    ltS27_boxOk 8 ⟨52763, 53787, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_429 :
    ltS27_boxOk 8 ⟨53787, 54811, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_430 :
    ltS27_boxOk 8 ⟨54811, 55835, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_431 :
    ltS27_boxOk 8 ⟨55835, 56859, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_432 :
    ltS27_boxOk 8 ⟨56859, 58907, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_433 :
    ltS27_boxOk 8 ⟨117814, 120347, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_434 :
    ltS27_boxOk 8 ⟨120347, 122880, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      9551 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      9 1 (ltS27_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_59 <|
  hr
private theorem ltS27_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      10511 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      9551 1024 (ltS27_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_119 <|
  hr
private theorem ltS27_sp8_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      11155 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      10511 1024 (ltS27_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_179 <|
  hr
private theorem ltS27_sp8_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      11475 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      11155 1024 (ltS27_sp8_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_239 <|
  hr
private theorem ltS27_sp8_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      12827 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      11475 1024 (ltS27_sp8_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_299 <|
  hr
private theorem ltS27_sp8_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      17819 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      12827 1024 (ltS27_sp8_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_359 <|
  hr
private theorem ltS27_sp8_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      44571 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      17819 1024 (ltS27_sp8_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_419 <|
  hr
private theorem ltS27_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      44571 1024 ltS27_sp8_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp8_434 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS27_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      8 60 1
      9 1 ltS27_sp8_boxes = true :=
  ltS27_sp8_ok_s0 <|
  ltS27_sp8_ok_s1 <|
  ltS27_sp8_ok_s2 <|
  ltS27_sp8_ok_s3 <|
  ltS27_sp8_ok_s4 <|
  ltS27_sp8_ok_s5 <|
  ltS27_sp8_ok_s6 <|
  ltS27_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
