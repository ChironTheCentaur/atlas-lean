/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS27Core

/-!
# Single Spin Chunk 5 for `[0.505550, 0.505700] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS27` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS27_sp12_0 :
    ltS27_boxOk 12 ⟨6656, 6657, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_1 :
    ltS27_boxOk 12 ⟨6657, 6659, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_2 :
    ltS27_boxOk 12 ⟨6659, 6661, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_3 :
    ltS27_boxOk 12 ⟨6661, 6665, 512, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_4 :
    ltS27_boxOk 12 ⟨6665, 6669, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_5 :
    ltS27_boxOk 12 ⟨6669, 6673, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_6 :
    ltS27_boxOk 12 ⟨6673, 6677, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_7 :
    ltS27_boxOk 12 ⟨6677, 6681, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_8 :
    ltS27_boxOk 12 ⟨6681, 6685, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_9 :
    ltS27_boxOk 12 ⟨6685, 6689, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_10 :
    ltS27_boxOk 12 ⟨6689, 6693, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_11 :
    ltS27_boxOk 12 ⟨6693, 6697, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_12 :
    ltS27_boxOk 12 ⟨6697, 6705, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_13 :
    ltS27_boxOk 12 ⟨6705, 6713, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_14 :
    ltS27_boxOk 12 ⟨6713, 6721, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_15 :
    ltS27_boxOk 12 ⟨6721, 6729, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_16 :
    ltS27_boxOk 12 ⟨6729, 6737, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_17 :
    ltS27_boxOk 12 ⟨6737, 6745, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_18 :
    ltS27_boxOk 12 ⟨6745, 6753, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_19 :
    ltS27_boxOk 12 ⟨6753, 6761, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_20 :
    ltS27_boxOk 12 ⟨6761, 6769, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_21 :
    ltS27_boxOk 12 ⟨6769, 6777, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_22 :
    ltS27_boxOk 12 ⟨6777, 6785, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_23 :
    ltS27_boxOk 12 ⟨6785, 6793, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_24 :
    ltS27_boxOk 12 ⟨6793, 6801, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_25 :
    ltS27_boxOk 12 ⟨6801, 6809, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_26 :
    ltS27_boxOk 12 ⟨6809, 6817, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_27 :
    ltS27_boxOk 12 ⟨6817, 6825, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_28 :
    ltS27_boxOk 12 ⟨6825, 6833, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_29 :
    ltS27_boxOk 12 ⟨6833, 6841, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_30 :
    ltS27_boxOk 12 ⟨6841, 6849, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_31 :
    ltS27_boxOk 12 ⟨6849, 6857, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_32 :
    ltS27_boxOk 12 ⟨6857, 6865, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_33 :
    ltS27_boxOk 12 ⟨6865, 6873, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_34 :
    ltS27_boxOk 12 ⟨6873, 6881, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_35 :
    ltS27_boxOk 12 ⟨6881, 6889, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_36 :
    ltS27_boxOk 12 ⟨6889, 6897, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_37 :
    ltS27_boxOk 12 ⟨6897, 6905, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_38 :
    ltS27_boxOk 12 ⟨6905, 6913, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_39 :
    ltS27_boxOk 12 ⟨6913, 6921, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_40 :
    ltS27_boxOk 12 ⟨6921, 6929, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_41 :
    ltS27_boxOk 12 ⟨6929, 6937, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_42 :
    ltS27_boxOk 12 ⟨6937, 6953, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_43 :
    ltS27_boxOk 12 ⟨6953, 6969, 512, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_44 :
    ltS27_boxOk 12 ⟨6969, 6985, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_45 :
    ltS27_boxOk 12 ⟨6985, 7001, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_46 :
    ltS27_boxOk 12 ⟨7001, 7017, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_47 :
    ltS27_boxOk 12 ⟨7017, 7033, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_48 :
    ltS27_boxOk 12 ⟨7033, 7049, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_49 :
    ltS27_boxOk 12 ⟨7049, 7065, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_50 :
    ltS27_boxOk 12 ⟨7065, 7081, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_51 :
    ltS27_boxOk 12 ⟨7081, 7097, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_52 :
    ltS27_boxOk 12 ⟨7097, 7113, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_53 :
    ltS27_boxOk 12 ⟨7113, 7129, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_54 :
    ltS27_boxOk 12 ⟨7129, 7145, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_55 :
    ltS27_boxOk 12 ⟨7145, 7161, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_56 :
    ltS27_boxOk 12 ⟨7161, 7177, 512, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_57 :
    ltS27_boxOk 12 ⟨7177, 7193, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_58 :
    ltS27_boxOk 12 ⟨7193, 7209, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_59 :
    ltS27_boxOk 12 ⟨7209, 7225, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_60 :
    ltS27_boxOk 12 ⟨7225, 7241, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_61 :
    ltS27_boxOk 12 ⟨7241, 7257, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_62 :
    ltS27_boxOk 12 ⟨7257, 7273, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_63 :
    ltS27_boxOk 12 ⟨7273, 7289, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_64 :
    ltS27_boxOk 12 ⟨7289, 7305, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_65 :
    ltS27_boxOk 12 ⟨7305, 7321, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_66 :
    ltS27_boxOk 12 ⟨7321, 7337, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_67 :
    ltS27_boxOk 12 ⟨7337, 7353, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_68 :
    ltS27_boxOk 12 ⟨7353, 7369, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_69 :
    ltS27_boxOk 12 ⟨7369, 7385, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_70 :
    ltS27_boxOk 12 ⟨7385, 7401, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_71 :
    ltS27_boxOk 12 ⟨7401, 7417, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_72 :
    ltS27_boxOk 12 ⟨7417, 7433, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_73 :
    ltS27_boxOk 12 ⟨7433, 7449, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_74 :
    ltS27_boxOk 12 ⟨7449, 7465, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_75 :
    ltS27_boxOk 12 ⟨7465, 7481, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_76 :
    ltS27_boxOk 12 ⟨7481, 7497, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_77 :
    ltS27_boxOk 12 ⟨7497, 7513, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_78 :
    ltS27_boxOk 12 ⟨7513, 7529, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_79 :
    ltS27_boxOk 12 ⟨7529, 7545, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_80 :
    ltS27_boxOk 12 ⟨7545, 7561, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_81 :
    ltS27_boxOk 12 ⟨7561, 7577, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_82 :
    ltS27_boxOk 12 ⟨7577, 7593, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_83 :
    ltS27_boxOk 12 ⟨7593, 7609, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_84 :
    ltS27_boxOk 12 ⟨7609, 7625, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_85 :
    ltS27_boxOk 12 ⟨7625, 7641, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_86 :
    ltS27_boxOk 12 ⟨7641, 7657, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_87 :
    ltS27_boxOk 12 ⟨7657, 7673, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_88 :
    ltS27_boxOk 12 ⟨7673, 7689, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_89 :
    ltS27_boxOk 12 ⟨7689, 7705, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_90 :
    ltS27_boxOk 12 ⟨7705, 7721, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_91 :
    ltS27_boxOk 12 ⟨7721, 7737, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_92 :
    ltS27_boxOk 12 ⟨7737, 7753, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_93 :
    ltS27_boxOk 12 ⟨7753, 7785, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_94 :
    ltS27_boxOk 12 ⟨7785, 7817, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_95 :
    ltS27_boxOk 12 ⟨7817, 7849, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_96 :
    ltS27_boxOk 12 ⟨7849, 7881, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_97 :
    ltS27_boxOk 12 ⟨7881, 7913, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_98 :
    ltS27_boxOk 12 ⟨7913, 7945, 512, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_99 :
    ltS27_boxOk 12 ⟨7945, 7977, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_100 :
    ltS27_boxOk 12 ⟨7977, 8009, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_101 :
    ltS27_boxOk 12 ⟨8009, 8041, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_102 :
    ltS27_boxOk 12 ⟨8041, 8073, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_103 :
    ltS27_boxOk 12 ⟨8073, 8105, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_104 :
    ltS27_boxOk 12 ⟨8105, 8137, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_105 :
    ltS27_boxOk 12 ⟨8137, 8169, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_106 :
    ltS27_boxOk 12 ⟨8169, 8201, 512, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_107 :
    ltS27_boxOk 12 ⟨8201, 8233, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_108 :
    ltS27_boxOk 12 ⟨8233, 8265, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_109 :
    ltS27_boxOk 12 ⟨8265, 8297, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_110 :
    ltS27_boxOk 12 ⟨8297, 8329, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_111 :
    ltS27_boxOk 12 ⟨8329, 8361, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_112 :
    ltS27_boxOk 12 ⟨8361, 8393, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_113 :
    ltS27_boxOk 12 ⟨8393, 8425, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_114 :
    ltS27_boxOk 12 ⟨8425, 8457, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_115 :
    ltS27_boxOk 12 ⟨8457, 8489, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_116 :
    ltS27_boxOk 12 ⟨8489, 8521, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_117 :
    ltS27_boxOk 12 ⟨8521, 8553, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_118 :
    ltS27_boxOk 12 ⟨8553, 8585, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_119 :
    ltS27_boxOk 12 ⟨8585, 8617, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_120 :
    ltS27_boxOk 12 ⟨8617, 8649, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_121 :
    ltS27_boxOk 12 ⟨8649, 8681, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_122 :
    ltS27_boxOk 12 ⟨8681, 8713, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_123 :
    ltS27_boxOk 12 ⟨8713, 8745, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_124 :
    ltS27_boxOk 12 ⟨8745, 8777, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_125 :
    ltS27_boxOk 12 ⟨8777, 8809, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_126 :
    ltS27_boxOk 12 ⟨8809, 8841, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_127 :
    ltS27_boxOk 12 ⟨8841, 8905, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_128 :
    ltS27_boxOk 12 ⟨8905, 8969, 512, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_129 :
    ltS27_boxOk 12 ⟨8969, 9033, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_130 :
    ltS27_boxOk 12 ⟨9033, 9097, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_131 :
    ltS27_boxOk 12 ⟨9097, 9161, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_132 :
    ltS27_boxOk 12 ⟨9161, 9225, 512, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_133 :
    ltS27_boxOk 12 ⟨9225, 9289, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_134 :
    ltS27_boxOk 12 ⟨9289, 9353, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_135 :
    ltS27_boxOk 12 ⟨9353, 9417, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_136 :
    ltS27_boxOk 12 ⟨9417, 9481, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_137 :
    ltS27_boxOk 12 ⟨9481, 9545, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_138 :
    ltS27_boxOk 12 ⟨9545, 9609, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_139 :
    ltS27_boxOk 12 ⟨9609, 9673, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_140 :
    ltS27_boxOk 12 ⟨9673, 9737, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_141 :
    ltS27_boxOk 12 ⟨9737, 9801, 512, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_142 :
    ltS27_boxOk 12 ⟨9801, 9865, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_143 :
    ltS27_boxOk 12 ⟨9865, 9929, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_144 :
    ltS27_boxOk 12 ⟨9929, 9993, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_145 :
    ltS27_boxOk 12 ⟨9993, 10057, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_146 :
    ltS27_boxOk 12 ⟨10057, 10121, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_147 :
    ltS27_boxOk 12 ⟨10121, 10185, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_148 :
    ltS27_boxOk 12 ⟨10185, 10249, 512, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_149 :
    ltS27_boxOk 12 ⟨10249, 10313, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_150 :
    ltS27_boxOk 12 ⟨10313, 10377, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_151 :
    ltS27_boxOk 12 ⟨10377, 10441, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_152 :
    ltS27_boxOk 12 ⟨10441, 10505, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_153 :
    ltS27_boxOk 12 ⟨10505, 10569, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_154 :
    ltS27_boxOk 12 ⟨10569, 10633, 512, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_155 :
    ltS27_boxOk 12 ⟨10633, 10761, 512, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_156 :
    ltS27_boxOk 12 ⟨10761, 10889, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_157 :
    ltS27_boxOk 12 ⟨10889, 11017, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_158 :
    ltS27_boxOk 12 ⟨11017, 11145, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_159 :
    ltS27_boxOk 12 ⟨11145, 11273, 512, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_160 :
    ltS27_boxOk 12 ⟨11273, 11401, 512, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_161 :
    ltS27_boxOk 12 ⟨11401, 11529, 512, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_162 :
    ltS27_boxOk 12 ⟨11529, 11657, 512, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_163 :
    ltS27_boxOk 12 ⟨11657, 11785, 512, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_164 :
    ltS27_boxOk 12 ⟨11785, 11913, 512, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_165 :
    ltS27_boxOk 12 ⟨11913, 12041, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_166 :
    ltS27_boxOk 12 ⟨12041, 12169, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_167 :
    ltS27_boxOk 12 ⟨12169, 12297, 512, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_168 :
    ltS27_boxOk 12 ⟨12297, 12425, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_169 :
    ltS27_boxOk 12 ⟨12425, 12553, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_170 :
    ltS27_boxOk 12 ⟨12553, 12681, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_171 :
    ltS27_boxOk 12 ⟨12681, 12809, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_172 :
    ltS27_boxOk 12 ⟨12809, 12937, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_173 :
    ltS27_boxOk 12 ⟨12937, 13065, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_174 :
    ltS27_boxOk 12 ⟨13065, 13193, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_175 :
    ltS27_boxOk 12 ⟨13193, 13321, 512, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_176 :
    ltS27_boxOk 12 ⟨13321, 13449, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_177 :
    ltS27_boxOk 12 ⟨13449, 13577, 512, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_178 :
    ltS27_boxOk 12 ⟨13577, 13833, 512, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_179 :
    ltS27_boxOk 12 ⟨13833, 14089, 512, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_180 :
    ltS27_boxOk 12 ⟨14089, 14345, 512, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_181 :
    ltS27_boxOk 12 ⟨14345, 14601, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_182 :
    ltS27_boxOk 12 ⟨14601, 14857, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_183 :
    ltS27_boxOk 12 ⟨14857, 15113, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_184 :
    ltS27_boxOk 12 ⟨15113, 15369, 512, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_185 :
    ltS27_boxOk 12 ⟨15369, 15625, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_186 :
    ltS27_boxOk 12 ⟨15625, 15881, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_187 :
    ltS27_boxOk 12 ⟨15881, 16137, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_188 :
    ltS27_boxOk 12 ⟨16137, 16393, 512, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_189 :
    ltS27_boxOk 12 ⟨16393, 16649, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_190 :
    ltS27_boxOk 12 ⟨16649, 16905, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_191 :
    ltS27_boxOk 12 ⟨16905, 17161, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_192 :
    ltS27_boxOk 12 ⟨17161, 17417, 512, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_193 :
    ltS27_boxOk 12 ⟨17417, 17673, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_194 :
    ltS27_boxOk 12 ⟨17673, 17929, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_195 :
    ltS27_boxOk 12 ⟨17929, 18185, 512, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_196 :
    ltS27_boxOk 12 ⟨18185, 18441, 512, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_197 :
    ltS27_boxOk 12 ⟨18441, 18697, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_198 :
    ltS27_boxOk 12 ⟨18697, 18953, 512, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_199 :
    ltS27_boxOk 12 ⟨18953, 19465, 512, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_200 :
    ltS27_boxOk 12 ⟨19465, 19977, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_201 :
    ltS27_boxOk 12 ⟨19977, 20489, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_202 :
    ltS27_boxOk 12 ⟨20489, 21001, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_203 :
    ltS27_boxOk 12 ⟨21001, 21513, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_204 :
    ltS27_boxOk 12 ⟨21513, 22025, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_205 :
    ltS27_boxOk 12 ⟨22025, 22537, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_206 :
    ltS27_boxOk 12 ⟨22537, 23049, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_207 :
    ltS27_boxOk 12 ⟨23049, 23561, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_208 :
    ltS27_boxOk 12 ⟨23561, 24073, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_209 :
    ltS27_boxOk 12 ⟨24073, 24585, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_210 :
    ltS27_boxOk 12 ⟨24585, 25097, 512, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_211 :
    ltS27_boxOk 12 ⟨25097, 25609, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_212 :
    ltS27_boxOk 12 ⟨25609, 26121, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_213 :
    ltS27_boxOk 12 ⟨26121, 26633, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_214 :
    ltS27_boxOk 12 ⟨26633, 27145, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_215 :
    ltS27_boxOk 12 ⟨27145, 27657, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_216 :
    ltS27_boxOk 12 ⟨27657, 28169, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_217 :
    ltS27_boxOk 12 ⟨28169, 28681, 512, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_218 :
    ltS27_boxOk 12 ⟨28681, 29193, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_219 :
    ltS27_boxOk 12 ⟨29193, 30217, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_220 :
    ltS27_boxOk 12 ⟨30217, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      12 60 1
      7225 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      12 60 1
      13 1 (ltS27_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_59 <|
  hr
private theorem ltS27_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      12 60 1
      8617 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      12 60 1
      7225 512 (ltS27_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_119 <|
  hr
private theorem ltS27_sp12_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      12 60 1
      14089 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      12 60 1
      8617 512 (ltS27_sp12_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_179 <|
  hr
private theorem ltS27_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      12 60 1
      14089 512 ltS27_sp12_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp12_220 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS27_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      12 60 1
      13 1 ltS27_sp12_boxes = true :=
  ltS27_sp12_ok_s0 <|
  ltS27_sp12_ok_s1 <|
  ltS27_sp12_ok_s2 <|
  ltS27_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
