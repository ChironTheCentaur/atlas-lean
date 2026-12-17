/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210bCore

/-!
# Single Spin Chunk 3 for `[0.505980, 0.506000] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS210b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210b_sp8_0 :
    ltS210b_boxOk 8 ⟨9216, 9217, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_1 :
    ltS210b_boxOk 8 ⟨9217, 9218, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_2 :
    ltS210b_boxOk 8 ⟨18436, 18437, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_3 :
    ltS210b_boxOk 8 ⟨18437, 18438, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_4 :
    ltS210b_boxOk 8 ⟨18438, 18439, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_5 :
    ltS210b_boxOk 8 ⟨18439, 18440, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_6 :
    ltS210b_boxOk 8 ⟨18440, 18441, 2048, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_7 :
    ltS210b_boxOk 8 ⟨18441, 18442, 2048, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_8 :
    ltS210b_boxOk 8 ⟨36884, 36885, 4096, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_9 :
    ltS210b_boxOk 8 ⟨36885, 36886, 4096, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_10 :
    ltS210b_boxOk 8 ⟨36886, 36887, 4096, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_11 :
    ltS210b_boxOk 8 ⟨36887, 36888, 4096, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_12 :
    ltS210b_boxOk 8 ⟨18444, 18445, 2048, 26, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_13 :
    ltS210b_boxOk 8 ⟨18445, 18446, 2048, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_14 :
    ltS210b_boxOk 8 ⟨18446, 18447, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_15 :
    ltS210b_boxOk 8 ⟨18447, 18448, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_16 :
    ltS210b_boxOk 8 ⟨18448, 18449, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_17 :
    ltS210b_boxOk 8 ⟨18449, 18451, 2048, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_18 :
    ltS210b_boxOk 8 ⟨18451, 18453, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_19 :
    ltS210b_boxOk 8 ⟨18453, 18455, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_20 :
    ltS210b_boxOk 8 ⟨18455, 18457, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_21 :
    ltS210b_boxOk 8 ⟨18457, 18459, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_22 :
    ltS210b_boxOk 8 ⟨18459, 18461, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_23 :
    ltS210b_boxOk 8 ⟨18461, 18465, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_24 :
    ltS210b_boxOk 8 ⟨18465, 18469, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_25 :
    ltS210b_boxOk 8 ⟨18469, 18473, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_26 :
    ltS210b_boxOk 8 ⟨18473, 18477, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_27 :
    ltS210b_boxOk 8 ⟨18477, 18481, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_28 :
    ltS210b_boxOk 8 ⟨18481, 18485, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_29 :
    ltS210b_boxOk 8 ⟨18485, 18489, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_30 :
    ltS210b_boxOk 8 ⟨18489, 18493, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_31 :
    ltS210b_boxOk 8 ⟨18493, 18501, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_32 :
    ltS210b_boxOk 8 ⟨18501, 18509, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_33 :
    ltS210b_boxOk 8 ⟨18509, 18517, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_34 :
    ltS210b_boxOk 8 ⟨18517, 18525, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_35 :
    ltS210b_boxOk 8 ⟨18525, 18533, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_36 :
    ltS210b_boxOk 8 ⟨18533, 18541, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_37 :
    ltS210b_boxOk 8 ⟨18541, 18549, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_38 :
    ltS210b_boxOk 8 ⟨18549, 18557, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_39 :
    ltS210b_boxOk 8 ⟨18557, 18565, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_40 :
    ltS210b_boxOk 8 ⟨18565, 18573, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_41 :
    ltS210b_boxOk 8 ⟨18573, 18581, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_42 :
    ltS210b_boxOk 8 ⟨18581, 18589, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_43 :
    ltS210b_boxOk 8 ⟨18589, 18605, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_44 :
    ltS210b_boxOk 8 ⟨18605, 18621, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_45 :
    ltS210b_boxOk 8 ⟨18621, 18637, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_46 :
    ltS210b_boxOk 8 ⟨18637, 18653, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_47 :
    ltS210b_boxOk 8 ⟨18653, 18669, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_48 :
    ltS210b_boxOk 8 ⟨18669, 18685, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_49 :
    ltS210b_boxOk 8 ⟨18685, 18701, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_50 :
    ltS210b_boxOk 8 ⟨18701, 18717, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_51 :
    ltS210b_boxOk 8 ⟨18717, 18733, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_52 :
    ltS210b_boxOk 8 ⟨18733, 18749, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_53 :
    ltS210b_boxOk 8 ⟨18749, 18765, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_54 :
    ltS210b_boxOk 8 ⟨18765, 18781, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_55 :
    ltS210b_boxOk 8 ⟨18781, 18797, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_56 :
    ltS210b_boxOk 8 ⟨18797, 18813, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_57 :
    ltS210b_boxOk 8 ⟨18813, 18829, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_58 :
    ltS210b_boxOk 8 ⟨18829, 18845, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_59 :
    ltS210b_boxOk 8 ⟨18845, 18861, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_60 :
    ltS210b_boxOk 8 ⟨18861, 18877, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_61 :
    ltS210b_boxOk 8 ⟨18877, 18893, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_62 :
    ltS210b_boxOk 8 ⟨18893, 18909, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_63 :
    ltS210b_boxOk 8 ⟨18909, 18941, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_64 :
    ltS210b_boxOk 8 ⟨18941, 18973, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_65 :
    ltS210b_boxOk 8 ⟨18973, 19005, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_66 :
    ltS210b_boxOk 8 ⟨19005, 19037, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_67 :
    ltS210b_boxOk 8 ⟨19037, 19069, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_68 :
    ltS210b_boxOk 8 ⟨19069, 19101, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_69 :
    ltS210b_boxOk 8 ⟨19101, 19133, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_70 :
    ltS210b_boxOk 8 ⟨19133, 19165, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_71 :
    ltS210b_boxOk 8 ⟨19165, 19197, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_72 :
    ltS210b_boxOk 8 ⟨19197, 19229, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_73 :
    ltS210b_boxOk 8 ⟨19229, 19261, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_74 :
    ltS210b_boxOk 8 ⟨19261, 19293, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_75 :
    ltS210b_boxOk 8 ⟨19293, 19325, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_76 :
    ltS210b_boxOk 8 ⟨19325, 19357, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_77 :
    ltS210b_boxOk 8 ⟨19357, 19389, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_78 :
    ltS210b_boxOk 8 ⟨19389, 19421, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_79 :
    ltS210b_boxOk 8 ⟨19421, 19453, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_80 :
    ltS210b_boxOk 8 ⟨19453, 19485, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_81 :
    ltS210b_boxOk 8 ⟨19485, 19517, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_82 :
    ltS210b_boxOk 8 ⟨19517, 19549, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_83 :
    ltS210b_boxOk 8 ⟨19549, 19581, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_84 :
    ltS210b_boxOk 8 ⟨19581, 19613, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_85 :
    ltS210b_boxOk 8 ⟨19613, 19645, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_86 :
    ltS210b_boxOk 8 ⟨19645, 19677, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_87 :
    ltS210b_boxOk 8 ⟨19677, 19709, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_88 :
    ltS210b_boxOk 8 ⟨19709, 19741, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_89 :
    ltS210b_boxOk 8 ⟨19741, 19773, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_90 :
    ltS210b_boxOk 8 ⟨19773, 19805, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_91 :
    ltS210b_boxOk 8 ⟨19805, 19837, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_92 :
    ltS210b_boxOk 8 ⟨19837, 19869, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_93 :
    ltS210b_boxOk 8 ⟨19869, 19901, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_94 :
    ltS210b_boxOk 8 ⟨19901, 19933, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_95 :
    ltS210b_boxOk 8 ⟨19933, 19965, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_96 :
    ltS210b_boxOk 8 ⟨19965, 19997, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_97 :
    ltS210b_boxOk 8 ⟨19997, 20029, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_98 :
    ltS210b_boxOk 8 ⟨20029, 20061, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_99 :
    ltS210b_boxOk 8 ⟨20061, 20093, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_100 :
    ltS210b_boxOk 8 ⟨20093, 20125, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_101 :
    ltS210b_boxOk 8 ⟨20125, 20157, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_102 :
    ltS210b_boxOk 8 ⟨20157, 20189, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_103 :
    ltS210b_boxOk 8 ⟨20189, 20221, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_104 :
    ltS210b_boxOk 8 ⟨20221, 20253, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_105 :
    ltS210b_boxOk 8 ⟨20253, 20285, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_106 :
    ltS210b_boxOk 8 ⟨20285, 20317, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_107 :
    ltS210b_boxOk 8 ⟨20317, 20349, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_108 :
    ltS210b_boxOk 8 ⟨20349, 20381, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_109 :
    ltS210b_boxOk 8 ⟨20381, 20413, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_110 :
    ltS210b_boxOk 8 ⟨20413, 20445, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_111 :
    ltS210b_boxOk 8 ⟨20445, 20477, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_112 :
    ltS210b_boxOk 8 ⟨20477, 20509, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_113 :
    ltS210b_boxOk 8 ⟨20509, 20541, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_114 :
    ltS210b_boxOk 8 ⟨20541, 20573, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_115 :
    ltS210b_boxOk 8 ⟨20573, 20605, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_116 :
    ltS210b_boxOk 8 ⟨20605, 20637, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_117 :
    ltS210b_boxOk 8 ⟨20637, 20669, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_118 :
    ltS210b_boxOk 8 ⟨20669, 20701, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_119 :
    ltS210b_boxOk 8 ⟨20701, 20733, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_120 :
    ltS210b_boxOk 8 ⟨20733, 20765, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_121 :
    ltS210b_boxOk 8 ⟨20765, 20797, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_122 :
    ltS210b_boxOk 8 ⟨20797, 20829, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_123 :
    ltS210b_boxOk 8 ⟨20829, 20861, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_124 :
    ltS210b_boxOk 8 ⟨20861, 20893, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_125 :
    ltS210b_boxOk 8 ⟨20893, 20925, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_126 :
    ltS210b_boxOk 8 ⟨20925, 20957, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_127 :
    ltS210b_boxOk 8 ⟨20957, 20989, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_128 :
    ltS210b_boxOk 8 ⟨20989, 21021, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_129 :
    ltS210b_boxOk 8 ⟨21021, 21053, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_130 :
    ltS210b_boxOk 8 ⟨21053, 21085, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_131 :
    ltS210b_boxOk 8 ⟨21085, 21117, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_132 :
    ltS210b_boxOk 8 ⟨21117, 21149, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_133 :
    ltS210b_boxOk 8 ⟨21149, 21181, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_134 :
    ltS210b_boxOk 8 ⟨21181, 21213, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_135 :
    ltS210b_boxOk 8 ⟨21213, 21245, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_136 :
    ltS210b_boxOk 8 ⟨21245, 21277, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_137 :
    ltS210b_boxOk 8 ⟨21277, 21309, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_138 :
    ltS210b_boxOk 8 ⟨21309, 21341, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_139 :
    ltS210b_boxOk 8 ⟨21341, 21373, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_140 :
    ltS210b_boxOk 8 ⟨21373, 21405, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_141 :
    ltS210b_boxOk 8 ⟨21405, 21437, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_142 :
    ltS210b_boxOk 8 ⟨21437, 21469, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_143 :
    ltS210b_boxOk 8 ⟨21469, 21501, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_144 :
    ltS210b_boxOk 8 ⟨21501, 21533, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_145 :
    ltS210b_boxOk 8 ⟨21533, 21565, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_146 :
    ltS210b_boxOk 8 ⟨21565, 21597, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_147 :
    ltS210b_boxOk 8 ⟨21597, 21629, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_148 :
    ltS210b_boxOk 8 ⟨21629, 21661, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_149 :
    ltS210b_boxOk 8 ⟨21661, 21693, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_150 :
    ltS210b_boxOk 8 ⟨21693, 21725, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_151 :
    ltS210b_boxOk 8 ⟨21725, 21757, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_152 :
    ltS210b_boxOk 8 ⟨21757, 21773, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_153 :
    ltS210b_boxOk 8 ⟨21773, 21789, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_154 :
    ltS210b_boxOk 8 ⟨21789, 21805, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_155 :
    ltS210b_boxOk 8 ⟨21805, 21821, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_156 :
    ltS210b_boxOk 8 ⟨21821, 21837, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_157 :
    ltS210b_boxOk 8 ⟨21837, 21853, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_158 :
    ltS210b_boxOk 8 ⟨21853, 21869, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_159 :
    ltS210b_boxOk 8 ⟨21869, 21885, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_160 :
    ltS210b_boxOk 8 ⟨21885, 21901, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_161 :
    ltS210b_boxOk 8 ⟨21901, 21917, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_162 :
    ltS210b_boxOk 8 ⟨21917, 21933, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_163 :
    ltS210b_boxOk 8 ⟨21933, 21949, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_164 :
    ltS210b_boxOk 8 ⟨21949, 21965, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_165 :
    ltS210b_boxOk 8 ⟨21965, 21981, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_166 :
    ltS210b_boxOk 8 ⟨21981, 21997, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_167 :
    ltS210b_boxOk 8 ⟨21997, 22013, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_168 :
    ltS210b_boxOk 8 ⟨22013, 22029, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_169 :
    ltS210b_boxOk 8 ⟨22029, 22045, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_170 :
    ltS210b_boxOk 8 ⟨22045, 22061, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_171 :
    ltS210b_boxOk 8 ⟨22061, 22077, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_172 :
    ltS210b_boxOk 8 ⟨22077, 22093, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_173 :
    ltS210b_boxOk 8 ⟨22093, 22109, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_174 :
    ltS210b_boxOk 8 ⟨22109, 22125, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_175 :
    ltS210b_boxOk 8 ⟨22125, 22141, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_176 :
    ltS210b_boxOk 8 ⟨22141, 22157, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_177 :
    ltS210b_boxOk 8 ⟨22157, 22173, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_178 :
    ltS210b_boxOk 8 ⟨22173, 22189, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_179 :
    ltS210b_boxOk 8 ⟨22189, 22205, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_180 :
    ltS210b_boxOk 8 ⟨22205, 22221, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_181 :
    ltS210b_boxOk 8 ⟨22221, 22237, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_182 :
    ltS210b_boxOk 8 ⟨22237, 22245, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_183 :
    ltS210b_boxOk 8 ⟨22245, 22253, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_184 :
    ltS210b_boxOk 8 ⟨22253, 22261, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_185 :
    ltS210b_boxOk 8 ⟨22261, 22269, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_186 :
    ltS210b_boxOk 8 ⟨22269, 22277, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_187 :
    ltS210b_boxOk 8 ⟨22277, 22285, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_188 :
    ltS210b_boxOk 8 ⟨22285, 22293, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_189 :
    ltS210b_boxOk 8 ⟨22293, 22301, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_190 :
    ltS210b_boxOk 8 ⟨22301, 22309, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_191 :
    ltS210b_boxOk 8 ⟨22309, 22317, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_192 :
    ltS210b_boxOk 8 ⟨22317, 22325, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_193 :
    ltS210b_boxOk 8 ⟨22325, 22333, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_194 :
    ltS210b_boxOk 8 ⟨22333, 22341, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_195 :
    ltS210b_boxOk 8 ⟨22341, 22349, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_196 :
    ltS210b_boxOk 8 ⟨22349, 22357, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_197 :
    ltS210b_boxOk 8 ⟨22357, 22365, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_198 :
    ltS210b_boxOk 8 ⟨22365, 22373, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_199 :
    ltS210b_boxOk 8 ⟨22373, 22381, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_200 :
    ltS210b_boxOk 8 ⟨22381, 22389, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_201 :
    ltS210b_boxOk 8 ⟨22389, 22397, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_202 :
    ltS210b_boxOk 8 ⟨22397, 22405, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_203 :
    ltS210b_boxOk 8 ⟨22405, 22413, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_204 :
    ltS210b_boxOk 8 ⟨22413, 22421, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_205 :
    ltS210b_boxOk 8 ⟨22421, 22429, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_206 :
    ltS210b_boxOk 8 ⟨22429, 22433, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_207 :
    ltS210b_boxOk 8 ⟨22433, 22437, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_208 :
    ltS210b_boxOk 8 ⟨22437, 22441, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_209 :
    ltS210b_boxOk 8 ⟨22441, 22445, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_210 :
    ltS210b_boxOk 8 ⟨22445, 22449, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_211 :
    ltS210b_boxOk 8 ⟨22449, 22453, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_212 :
    ltS210b_boxOk 8 ⟨22453, 22457, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_213 :
    ltS210b_boxOk 8 ⟨22457, 22461, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_214 :
    ltS210b_boxOk 8 ⟨22461, 22465, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_215 :
    ltS210b_boxOk 8 ⟨22465, 22469, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_216 :
    ltS210b_boxOk 8 ⟨22469, 22473, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_217 :
    ltS210b_boxOk 8 ⟨22473, 22477, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_218 :
    ltS210b_boxOk 8 ⟨22477, 22481, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_219 :
    ltS210b_boxOk 8 ⟨22481, 22485, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_220 :
    ltS210b_boxOk 8 ⟨22485, 22489, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_221 :
    ltS210b_boxOk 8 ⟨22489, 22497, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_222 :
    ltS210b_boxOk 8 ⟨22497, 22505, 2048, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_223 :
    ltS210b_boxOk 8 ⟨22505, 22513, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_224 :
    ltS210b_boxOk 8 ⟨22513, 22521, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_225 :
    ltS210b_boxOk 8 ⟨22521, 22529, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_226 :
    ltS210b_boxOk 8 ⟨22529, 22537, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_227 :
    ltS210b_boxOk 8 ⟨22537, 22545, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_228 :
    ltS210b_boxOk 8 ⟨22545, 22553, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_229 :
    ltS210b_boxOk 8 ⟨22553, 22561, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_230 :
    ltS210b_boxOk 8 ⟨22561, 22569, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_231 :
    ltS210b_boxOk 8 ⟨22569, 22577, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_232 :
    ltS210b_boxOk 8 ⟨22577, 22585, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_233 :
    ltS210b_boxOk 8 ⟨22585, 22593, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_234 :
    ltS210b_boxOk 8 ⟨22593, 22601, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_235 :
    ltS210b_boxOk 8 ⟨22601, 22609, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_236 :
    ltS210b_boxOk 8 ⟨22609, 22617, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_237 :
    ltS210b_boxOk 8 ⟨22617, 22625, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_238 :
    ltS210b_boxOk 8 ⟨22625, 22633, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_239 :
    ltS210b_boxOk 8 ⟨22633, 22641, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_240 :
    ltS210b_boxOk 8 ⟨22641, 22649, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_241 :
    ltS210b_boxOk 8 ⟨22649, 22657, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_242 :
    ltS210b_boxOk 8 ⟨22657, 22665, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_243 :
    ltS210b_boxOk 8 ⟨22665, 22681, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_244 :
    ltS210b_boxOk 8 ⟨22681, 22697, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_245 :
    ltS210b_boxOk 8 ⟨22697, 22713, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_246 :
    ltS210b_boxOk 8 ⟨22713, 22729, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_247 :
    ltS210b_boxOk 8 ⟨22729, 22745, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_248 :
    ltS210b_boxOk 8 ⟨22745, 22761, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_249 :
    ltS210b_boxOk 8 ⟨22761, 22777, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_250 :
    ltS210b_boxOk 8 ⟨22777, 22793, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_251 :
    ltS210b_boxOk 8 ⟨22793, 22809, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_252 :
    ltS210b_boxOk 8 ⟨22809, 22825, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_253 :
    ltS210b_boxOk 8 ⟨22825, 22841, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_254 :
    ltS210b_boxOk 8 ⟨22841, 22857, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_255 :
    ltS210b_boxOk 8 ⟨22857, 22873, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_256 :
    ltS210b_boxOk 8 ⟨22873, 22889, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_257 :
    ltS210b_boxOk 8 ⟨22889, 22905, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_258 :
    ltS210b_boxOk 8 ⟨22905, 22921, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_259 :
    ltS210b_boxOk 8 ⟨22921, 22937, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_260 :
    ltS210b_boxOk 8 ⟨22937, 22953, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_261 :
    ltS210b_boxOk 8 ⟨22953, 22969, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_262 :
    ltS210b_boxOk 8 ⟨22969, 22985, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_263 :
    ltS210b_boxOk 8 ⟨22985, 23001, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_264 :
    ltS210b_boxOk 8 ⟨23001, 23017, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_265 :
    ltS210b_boxOk 8 ⟨23017, 23033, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_266 :
    ltS210b_boxOk 8 ⟨23033, 23065, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_267 :
    ltS210b_boxOk 8 ⟨23065, 23097, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_268 :
    ltS210b_boxOk 8 ⟨23097, 23129, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_269 :
    ltS210b_boxOk 8 ⟨23129, 23161, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_270 :
    ltS210b_boxOk 8 ⟨23161, 23193, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_271 :
    ltS210b_boxOk 8 ⟨23193, 23225, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_272 :
    ltS210b_boxOk 8 ⟨23225, 23257, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_273 :
    ltS210b_boxOk 8 ⟨23257, 23289, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_274 :
    ltS210b_boxOk 8 ⟨23289, 23321, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_275 :
    ltS210b_boxOk 8 ⟨23321, 23353, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_276 :
    ltS210b_boxOk 8 ⟨23353, 23385, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_277 :
    ltS210b_boxOk 8 ⟨23385, 23417, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_278 :
    ltS210b_boxOk 8 ⟨23417, 23449, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_279 :
    ltS210b_boxOk 8 ⟨23449, 23481, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_280 :
    ltS210b_boxOk 8 ⟨23481, 23513, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_281 :
    ltS210b_boxOk 8 ⟨23513, 23545, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_282 :
    ltS210b_boxOk 8 ⟨23545, 23577, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_283 :
    ltS210b_boxOk 8 ⟨23577, 23609, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_284 :
    ltS210b_boxOk 8 ⟨23609, 23641, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_285 :
    ltS210b_boxOk 8 ⟨23641, 23673, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_286 :
    ltS210b_boxOk 8 ⟨23673, 23705, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_287 :
    ltS210b_boxOk 8 ⟨23705, 23737, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_288 :
    ltS210b_boxOk 8 ⟨23737, 23769, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_289 :
    ltS210b_boxOk 8 ⟨23769, 23801, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_290 :
    ltS210b_boxOk 8 ⟨23801, 23833, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_291 :
    ltS210b_boxOk 8 ⟨23833, 23865, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_292 :
    ltS210b_boxOk 8 ⟨23865, 23897, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_293 :
    ltS210b_boxOk 8 ⟨23897, 23929, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_294 :
    ltS210b_boxOk 8 ⟨23929, 23993, 2048, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_295 :
    ltS210b_boxOk 8 ⟨23993, 24057, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_296 :
    ltS210b_boxOk 8 ⟨24057, 24121, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_297 :
    ltS210b_boxOk 8 ⟨24121, 24185, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_298 :
    ltS210b_boxOk 8 ⟨24185, 24249, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_299 :
    ltS210b_boxOk 8 ⟨24249, 24313, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_300 :
    ltS210b_boxOk 8 ⟨24313, 24377, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_301 :
    ltS210b_boxOk 8 ⟨24377, 24441, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_302 :
    ltS210b_boxOk 8 ⟨24441, 24505, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_303 :
    ltS210b_boxOk 8 ⟨24505, 24569, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_304 :
    ltS210b_boxOk 8 ⟨24569, 24633, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_305 :
    ltS210b_boxOk 8 ⟨24633, 24697, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_306 :
    ltS210b_boxOk 8 ⟨24697, 24761, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_307 :
    ltS210b_boxOk 8 ⟨24761, 24825, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_308 :
    ltS210b_boxOk 8 ⟨24825, 24889, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_309 :
    ltS210b_boxOk 8 ⟨24889, 24953, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_310 :
    ltS210b_boxOk 8 ⟨24953, 25017, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_311 :
    ltS210b_boxOk 8 ⟨25017, 25081, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_312 :
    ltS210b_boxOk 8 ⟨25081, 25145, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_313 :
    ltS210b_boxOk 8 ⟨25145, 25209, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_314 :
    ltS210b_boxOk 8 ⟨25209, 25273, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_315 :
    ltS210b_boxOk 8 ⟨25273, 25337, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_316 :
    ltS210b_boxOk 8 ⟨25337, 25401, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_317 :
    ltS210b_boxOk 8 ⟨25401, 25465, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_318 :
    ltS210b_boxOk 8 ⟨25465, 25529, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_319 :
    ltS210b_boxOk 8 ⟨25529, 25593, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_320 :
    ltS210b_boxOk 8 ⟨25593, 25657, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_321 :
    ltS210b_boxOk 8 ⟨25657, 25721, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_322 :
    ltS210b_boxOk 8 ⟨25721, 25785, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_323 :
    ltS210b_boxOk 8 ⟨25785, 25849, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_324 :
    ltS210b_boxOk 8 ⟨25849, 25913, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_325 :
    ltS210b_boxOk 8 ⟨25913, 25977, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_326 :
    ltS210b_boxOk 8 ⟨25977, 26041, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_327 :
    ltS210b_boxOk 8 ⟨26041, 26169, 2048, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_328 :
    ltS210b_boxOk 8 ⟨26169, 26297, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_329 :
    ltS210b_boxOk 8 ⟨26297, 26425, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_330 :
    ltS210b_boxOk 8 ⟨26425, 26553, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_331 :
    ltS210b_boxOk 8 ⟨26553, 26681, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_332 :
    ltS210b_boxOk 8 ⟨26681, 26809, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_333 :
    ltS210b_boxOk 8 ⟨26809, 26937, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_334 :
    ltS210b_boxOk 8 ⟨26937, 27065, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_335 :
    ltS210b_boxOk 8 ⟨27065, 27193, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_336 :
    ltS210b_boxOk 8 ⟨27193, 27321, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_337 :
    ltS210b_boxOk 8 ⟨27321, 27449, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_338 :
    ltS210b_boxOk 8 ⟨27449, 27577, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_339 :
    ltS210b_boxOk 8 ⟨27577, 27705, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_340 :
    ltS210b_boxOk 8 ⟨27705, 27833, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_341 :
    ltS210b_boxOk 8 ⟨27833, 27961, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_342 :
    ltS210b_boxOk 8 ⟨27961, 28089, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_343 :
    ltS210b_boxOk 8 ⟨28089, 28217, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_344 :
    ltS210b_boxOk 8 ⟨28217, 28345, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_345 :
    ltS210b_boxOk 8 ⟨28345, 28473, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_346 :
    ltS210b_boxOk 8 ⟨28473, 28601, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_347 :
    ltS210b_boxOk 8 ⟨28601, 28729, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_348 :
    ltS210b_boxOk 8 ⟨28729, 28857, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_349 :
    ltS210b_boxOk 8 ⟨28857, 28985, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_350 :
    ltS210b_boxOk 8 ⟨28985, 29113, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_351 :
    ltS210b_boxOk 8 ⟨29113, 29241, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_352 :
    ltS210b_boxOk 8 ⟨29241, 29369, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_353 :
    ltS210b_boxOk 8 ⟨29369, 29497, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_354 :
    ltS210b_boxOk 8 ⟨29497, 29625, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_355 :
    ltS210b_boxOk 8 ⟨29625, 29753, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_356 :
    ltS210b_boxOk 8 ⟨29753, 29881, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_357 :
    ltS210b_boxOk 8 ⟨29881, 30009, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_358 :
    ltS210b_boxOk 8 ⟨30009, 30137, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_359 :
    ltS210b_boxOk 8 ⟨30137, 30265, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_360 :
    ltS210b_boxOk 8 ⟨30265, 30521, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_361 :
    ltS210b_boxOk 8 ⟨30521, 30777, 2048, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_362 :
    ltS210b_boxOk 8 ⟨30777, 31033, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_363 :
    ltS210b_boxOk 8 ⟨31033, 31289, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_364 :
    ltS210b_boxOk 8 ⟨31289, 31545, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_365 :
    ltS210b_boxOk 8 ⟨31545, 31801, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_366 :
    ltS210b_boxOk 8 ⟨31801, 32057, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_367 :
    ltS210b_boxOk 8 ⟨32057, 32313, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_368 :
    ltS210b_boxOk 8 ⟨32313, 32569, 2048, 23, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_369 :
    ltS210b_boxOk 8 ⟨32569, 32825, 2048, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_370 :
    ltS210b_boxOk 8 ⟨32825, 33081, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_371 :
    ltS210b_boxOk 8 ⟨33081, 33337, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_372 :
    ltS210b_boxOk 8 ⟨33337, 33593, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_373 :
    ltS210b_boxOk 8 ⟨33593, 33849, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_374 :
    ltS210b_boxOk 8 ⟨33849, 34105, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_375 :
    ltS210b_boxOk 8 ⟨34105, 34361, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_376 :
    ltS210b_boxOk 8 ⟨34361, 34617, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_377 :
    ltS210b_boxOk 8 ⟨34617, 34873, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_378 :
    ltS210b_boxOk 8 ⟨34873, 35129, 2048, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_379 :
    ltS210b_boxOk 8 ⟨35129, 35385, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_380 :
    ltS210b_boxOk 8 ⟨35385, 35641, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_381 :
    ltS210b_boxOk 8 ⟨35641, 35897, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_382 :
    ltS210b_boxOk 8 ⟨35897, 36153, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_383 :
    ltS210b_boxOk 8 ⟨36153, 36409, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_384 :
    ltS210b_boxOk 8 ⟨36409, 36665, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_385 :
    ltS210b_boxOk 8 ⟨36665, 36921, 2048, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_386 :
    ltS210b_boxOk 8 ⟨36921, 37177, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_387 :
    ltS210b_boxOk 8 ⟨37177, 37433, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_388 :
    ltS210b_boxOk 8 ⟨37433, 37945, 2048, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_389 :
    ltS210b_boxOk 8 ⟨37945, 38457, 2048, 21, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_390 :
    ltS210b_boxOk 8 ⟨38457, 38969, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_391 :
    ltS210b_boxOk 8 ⟨38969, 39481, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_392 :
    ltS210b_boxOk 8 ⟨39481, 39993, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_393 :
    ltS210b_boxOk 8 ⟨39993, 40505, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_394 :
    ltS210b_boxOk 8 ⟨40505, 41017, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_395 :
    ltS210b_boxOk 8 ⟨41017, 41529, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_396 :
    ltS210b_boxOk 8 ⟨41529, 42041, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_397 :
    ltS210b_boxOk 8 ⟨42041, 42553, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_398 :
    ltS210b_boxOk 8 ⟨42553, 43065, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_399 :
    ltS210b_boxOk 8 ⟨43065, 43577, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_400 :
    ltS210b_boxOk 8 ⟨43577, 44089, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_401 :
    ltS210b_boxOk 8 ⟨44089, 44601, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_402 :
    ltS210b_boxOk 8 ⟨44601, 45113, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_403 :
    ltS210b_boxOk 8 ⟨45113, 45625, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_404 :
    ltS210b_boxOk 8 ⟨45625, 46137, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_405 :
    ltS210b_boxOk 8 ⟨46137, 46649, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_406 :
    ltS210b_boxOk 8 ⟨46649, 47161, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_407 :
    ltS210b_boxOk 8 ⟨47161, 47673, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_408 :
    ltS210b_boxOk 8 ⟨47673, 48185, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_409 :
    ltS210b_boxOk 8 ⟨48185, 48697, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_410 :
    ltS210b_boxOk 8 ⟨48697, 49209, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_411 :
    ltS210b_boxOk 8 ⟨49209, 50233, 2048, 18, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_412 :
    ltS210b_boxOk 8 ⟨50233, 51257, 2048, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_413 :
    ltS210b_boxOk 8 ⟨51257, 52281, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_414 :
    ltS210b_boxOk 8 ⟨52281, 53305, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_415 :
    ltS210b_boxOk 8 ⟨53305, 54329, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_416 :
    ltS210b_boxOk 8 ⟨54329, 55353, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_417 :
    ltS210b_boxOk 8 ⟨55353, 56377, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_418 :
    ltS210b_boxOk 8 ⟨56377, 57401, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_419 :
    ltS210b_boxOk 8 ⟨57401, 58425, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_420 :
    ltS210b_boxOk 8 ⟨58425, 59449, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_421 :
    ltS210b_boxOk 8 ⟨59449, 60473, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_422 :
    ltS210b_boxOk 8 ⟨60473, 61497, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_423 :
    ltS210b_boxOk 8 ⟨61497, 62521, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_424 :
    ltS210b_boxOk 8 ⟨62521, 63545, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_425 :
    ltS210b_boxOk 8 ⟨63545, 64569, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_426 :
    ltS210b_boxOk 8 ⟨64569, 65593, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_427 :
    ltS210b_boxOk 8 ⟨65593, 66617, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_428 :
    ltS210b_boxOk 8 ⟨66617, 67641, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_429 :
    ltS210b_boxOk 8 ⟨67641, 68665, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_430 :
    ltS210b_boxOk 8 ⟨68665, 69689, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_431 :
    ltS210b_boxOk 8 ⟨69689, 70713, 2048, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_432 :
    ltS210b_boxOk 8 ⟨70713, 72761, 2048, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_433 :
    ltS210b_boxOk 8 ⟨72761, 74809, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_434 :
    ltS210b_boxOk 8 ⟨74809, 76857, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_435 :
    ltS210b_boxOk 8 ⟨76857, 78905, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_436 :
    ltS210b_boxOk 8 ⟨78905, 80953, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_437 :
    ltS210b_boxOk 8 ⟨80953, 83001, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_438 :
    ltS210b_boxOk 8 ⟨83001, 85049, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_439 :
    ltS210b_boxOk 8 ⟨85049, 87097, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_440 :
    ltS210b_boxOk 8 ⟨87097, 89145, 2048, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_441 :
    ltS210b_boxOk 8 ⟨89145, 91193, 2048, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_442 :
    ltS210b_boxOk 8 ⟨91193, 93241, 2048, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_443 :
    ltS210b_boxOk 8 ⟨93241, 95289, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_444 :
    ltS210b_boxOk 8 ⟨95289, 97337, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_445 :
    ltS210b_boxOk 8 ⟨97337, 99385, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_446 :
    ltS210b_boxOk 8 ⟨99385, 101433, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_447 :
    ltS210b_boxOk 8 ⟨101433, 103481, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_448 :
    ltS210b_boxOk 8 ⟨103481, 105529, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_449 :
    ltS210b_boxOk 8 ⟨105529, 107577, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_450 :
    ltS210b_boxOk 8 ⟨107577, 109625, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_451 :
    ltS210b_boxOk 8 ⟨109625, 111673, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_452 :
    ltS210b_boxOk 8 ⟨111673, 113721, 2048, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_453 :
    ltS210b_boxOk 8 ⟨113721, 117817, 2048, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_454 :
    ltS210b_boxOk 8 ⟨235634, 240697, 4096, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_455 :
    ltS210b_boxOk 8 ⟨240697, 245760, 4096, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      18861 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      9 1 (ltS210b_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_59 <|
  hr
private theorem ltS210b_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      20733 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      18861 2048 (ltS210b_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_119 <|
  hr
private theorem ltS210b_sp8_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      22205 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      20733 2048 (ltS210b_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_179 <|
  hr
private theorem ltS210b_sp8_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      22641 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      22205 2048 (ltS210b_sp8_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_239 <|
  hr
private theorem ltS210b_sp8_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      24313 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      22641 2048 (ltS210b_sp8_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_299 <|
  hr
private theorem ltS210b_sp8_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      30265 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      24313 2048 (ltS210b_sp8_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_359 <|
  hr
private theorem ltS210b_sp8_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      58425 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      30265 2048 (ltS210b_sp8_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_419 <|
  hr
private theorem ltS210b_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      58425 2048 ltS210b_sp8_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp8_455 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210b_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      8 60 1
      9 1 ltS210b_sp8_boxes = true :=
  ltS210b_sp8_ok_s0 <|
  ltS210b_sp8_ok_s1 <|
  ltS210b_sp8_ok_s2 <|
  ltS210b_sp8_ok_s3 <|
  ltS210b_sp8_ok_s4 <|
  ltS210b_sp8_ok_s5 <|
  ltS210b_sp8_ok_s6 <|
  ltS210b_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
