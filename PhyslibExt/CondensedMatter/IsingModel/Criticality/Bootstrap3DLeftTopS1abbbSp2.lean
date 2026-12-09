/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbbCore

/-!
# Single Spin Chunk 2 for `[0.5013125, 0.5015] (Δ_ε ≥ 1.0900)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS1abbb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abbb_sp6_0 :
    ltS1abbb_boxOk 6 ⟨7168, 7169, 1024, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_1 :
    ltS1abbb_boxOk 6 ⟨7169, 7171, 1024, 17, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_2 :
    ltS1abbb_boxOk 6 ⟨7171, 7173, 1024, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_3 :
    ltS1abbb_boxOk 6 ⟨7173, 7175, 1024, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_4 :
    ltS1abbb_boxOk 6 ⟨7175, 7177, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_5 :
    ltS1abbb_boxOk 6 ⟨7177, 7181, 1024, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_6 :
    ltS1abbb_boxOk 6 ⟨7181, 7185, 1024, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_7 :
    ltS1abbb_boxOk 6 ⟨7185, 7189, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_8 :
    ltS1abbb_boxOk 6 ⟨7189, 7193, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_9 :
    ltS1abbb_boxOk 6 ⟨7193, 7197, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_10 :
    ltS1abbb_boxOk 6 ⟨7197, 7201, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_11 :
    ltS1abbb_boxOk 6 ⟨7201, 7205, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_12 :
    ltS1abbb_boxOk 6 ⟨7205, 7209, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_13 :
    ltS1abbb_boxOk 6 ⟨7209, 7217, 1024, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_14 :
    ltS1abbb_boxOk 6 ⟨7217, 7225, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_15 :
    ltS1abbb_boxOk 6 ⟨7225, 7233, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_16 :
    ltS1abbb_boxOk 6 ⟨7233, 7241, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_17 :
    ltS1abbb_boxOk 6 ⟨7241, 7249, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_18 :
    ltS1abbb_boxOk 6 ⟨7249, 7257, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_19 :
    ltS1abbb_boxOk 6 ⟨7257, 7265, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_20 :
    ltS1abbb_boxOk 6 ⟨7265, 7273, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_21 :
    ltS1abbb_boxOk 6 ⟨7273, 7281, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_22 :
    ltS1abbb_boxOk 6 ⟨7281, 7289, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_23 :
    ltS1abbb_boxOk 6 ⟨7289, 7297, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_24 :
    ltS1abbb_boxOk 6 ⟨7297, 7305, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_25 :
    ltS1abbb_boxOk 6 ⟨7305, 7321, 1024, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_26 :
    ltS1abbb_boxOk 6 ⟨7321, 7337, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_27 :
    ltS1abbb_boxOk 6 ⟨7337, 7353, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_28 :
    ltS1abbb_boxOk 6 ⟨7353, 7369, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_29 :
    ltS1abbb_boxOk 6 ⟨7369, 7385, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_30 :
    ltS1abbb_boxOk 6 ⟨7385, 7401, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_31 :
    ltS1abbb_boxOk 6 ⟨7401, 7417, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_32 :
    ltS1abbb_boxOk 6 ⟨7417, 7433, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_33 :
    ltS1abbb_boxOk 6 ⟨7433, 7449, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_34 :
    ltS1abbb_boxOk 6 ⟨7449, 7465, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_35 :
    ltS1abbb_boxOk 6 ⟨7465, 7481, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_36 :
    ltS1abbb_boxOk 6 ⟨7481, 7497, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_37 :
    ltS1abbb_boxOk 6 ⟨7497, 7513, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_38 :
    ltS1abbb_boxOk 6 ⟨7513, 7529, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_39 :
    ltS1abbb_boxOk 6 ⟨7529, 7545, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_40 :
    ltS1abbb_boxOk 6 ⟨7545, 7561, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_41 :
    ltS1abbb_boxOk 6 ⟨7561, 7577, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_42 :
    ltS1abbb_boxOk 6 ⟨7577, 7593, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_43 :
    ltS1abbb_boxOk 6 ⟨7593, 7609, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_44 :
    ltS1abbb_boxOk 6 ⟨7609, 7625, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_45 :
    ltS1abbb_boxOk 6 ⟨7625, 7657, 1024, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_46 :
    ltS1abbb_boxOk 6 ⟨7657, 7689, 1024, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_47 :
    ltS1abbb_boxOk 6 ⟨7689, 7721, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_48 :
    ltS1abbb_boxOk 6 ⟨7721, 7753, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_49 :
    ltS1abbb_boxOk 6 ⟨7753, 7785, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_50 :
    ltS1abbb_boxOk 6 ⟨7785, 7817, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_51 :
    ltS1abbb_boxOk 6 ⟨7817, 7849, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_52 :
    ltS1abbb_boxOk 6 ⟨7849, 7881, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_53 :
    ltS1abbb_boxOk 6 ⟨7881, 7913, 1024, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_54 :
    ltS1abbb_boxOk 6 ⟨7913, 7945, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_55 :
    ltS1abbb_boxOk 6 ⟨7945, 7977, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_56 :
    ltS1abbb_boxOk 6 ⟨7977, 8009, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_57 :
    ltS1abbb_boxOk 6 ⟨8009, 8041, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_58 :
    ltS1abbb_boxOk 6 ⟨8041, 8073, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_59 :
    ltS1abbb_boxOk 6 ⟨8073, 8105, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_60 :
    ltS1abbb_boxOk 6 ⟨8105, 8137, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_61 :
    ltS1abbb_boxOk 6 ⟨8137, 8169, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_62 :
    ltS1abbb_boxOk 6 ⟨8169, 8201, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_63 :
    ltS1abbb_boxOk 6 ⟨8201, 8233, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_64 :
    ltS1abbb_boxOk 6 ⟨8233, 8265, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_65 :
    ltS1abbb_boxOk 6 ⟨8265, 8297, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_66 :
    ltS1abbb_boxOk 6 ⟨8297, 8329, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_67 :
    ltS1abbb_boxOk 6 ⟨8329, 8361, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_68 :
    ltS1abbb_boxOk 6 ⟨8361, 8393, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_69 :
    ltS1abbb_boxOk 6 ⟨8393, 8425, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_70 :
    ltS1abbb_boxOk 6 ⟨8425, 8457, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_71 :
    ltS1abbb_boxOk 6 ⟨8457, 8489, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_72 :
    ltS1abbb_boxOk 6 ⟨8489, 8521, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_73 :
    ltS1abbb_boxOk 6 ⟨8521, 8553, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_74 :
    ltS1abbb_boxOk 6 ⟨8553, 8585, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_75 :
    ltS1abbb_boxOk 6 ⟨8585, 8617, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_76 :
    ltS1abbb_boxOk 6 ⟨8617, 8649, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_77 :
    ltS1abbb_boxOk 6 ⟨8649, 8681, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_78 :
    ltS1abbb_boxOk 6 ⟨8681, 8713, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_79 :
    ltS1abbb_boxOk 6 ⟨8713, 8745, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_80 :
    ltS1abbb_boxOk 6 ⟨8745, 8777, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_81 :
    ltS1abbb_boxOk 6 ⟨8777, 8809, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_82 :
    ltS1abbb_boxOk 6 ⟨8809, 8841, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_83 :
    ltS1abbb_boxOk 6 ⟨8841, 8873, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_84 :
    ltS1abbb_boxOk 6 ⟨8873, 8905, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_85 :
    ltS1abbb_boxOk 6 ⟨8905, 8969, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_86 :
    ltS1abbb_boxOk 6 ⟨8969, 9033, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_87 :
    ltS1abbb_boxOk 6 ⟨9033, 9097, 1024, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_88 :
    ltS1abbb_boxOk 6 ⟨9097, 9161, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_89 :
    ltS1abbb_boxOk 6 ⟨9161, 9225, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_90 :
    ltS1abbb_boxOk 6 ⟨9225, 9289, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_91 :
    ltS1abbb_boxOk 6 ⟨9289, 9353, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_92 :
    ltS1abbb_boxOk 6 ⟨9353, 9417, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_93 :
    ltS1abbb_boxOk 6 ⟨9417, 9481, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_94 :
    ltS1abbb_boxOk 6 ⟨9481, 9545, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_95 :
    ltS1abbb_boxOk 6 ⟨9545, 9609, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_96 :
    ltS1abbb_boxOk 6 ⟨9609, 9673, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_97 :
    ltS1abbb_boxOk 6 ⟨9673, 9737, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_98 :
    ltS1abbb_boxOk 6 ⟨9737, 9801, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_99 :
    ltS1abbb_boxOk 6 ⟨9801, 9865, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_100 :
    ltS1abbb_boxOk 6 ⟨9865, 9929, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_101 :
    ltS1abbb_boxOk 6 ⟨9929, 9993, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_102 :
    ltS1abbb_boxOk 6 ⟨9993, 10057, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_103 :
    ltS1abbb_boxOk 6 ⟨10057, 10121, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_104 :
    ltS1abbb_boxOk 6 ⟨10121, 10185, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_105 :
    ltS1abbb_boxOk 6 ⟨10185, 10249, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_106 :
    ltS1abbb_boxOk 6 ⟨10249, 10313, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_107 :
    ltS1abbb_boxOk 6 ⟨10313, 10377, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_108 :
    ltS1abbb_boxOk 6 ⟨10377, 10441, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_109 :
    ltS1abbb_boxOk 6 ⟨10441, 10505, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_110 :
    ltS1abbb_boxOk 6 ⟨10505, 10569, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_111 :
    ltS1abbb_boxOk 6 ⟨10569, 10697, 1024, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_112 :
    ltS1abbb_boxOk 6 ⟨10697, 10825, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_113 :
    ltS1abbb_boxOk 6 ⟨10825, 10953, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_114 :
    ltS1abbb_boxOk 6 ⟨10953, 11081, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_115 :
    ltS1abbb_boxOk 6 ⟨11081, 11209, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_116 :
    ltS1abbb_boxOk 6 ⟨11209, 11337, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_117 :
    ltS1abbb_boxOk 6 ⟨11337, 11465, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_118 :
    ltS1abbb_boxOk 6 ⟨11465, 11593, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_119 :
    ltS1abbb_boxOk 6 ⟨11593, 11721, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_120 :
    ltS1abbb_boxOk 6 ⟨11721, 11849, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_121 :
    ltS1abbb_boxOk 6 ⟨11849, 11977, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_122 :
    ltS1abbb_boxOk 6 ⟨11977, 12105, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_123 :
    ltS1abbb_boxOk 6 ⟨12105, 12233, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_124 :
    ltS1abbb_boxOk 6 ⟨12233, 12361, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_125 :
    ltS1abbb_boxOk 6 ⟨12361, 12489, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_126 :
    ltS1abbb_boxOk 6 ⟨12489, 12617, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_127 :
    ltS1abbb_boxOk 6 ⟨12617, 12745, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_128 :
    ltS1abbb_boxOk 6 ⟨12745, 13001, 1024, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_129 :
    ltS1abbb_boxOk 6 ⟨13001, 13257, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_130 :
    ltS1abbb_boxOk 6 ⟨13257, 13513, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_131 :
    ltS1abbb_boxOk 6 ⟨13513, 13769, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_132 :
    ltS1abbb_boxOk 6 ⟨13769, 14025, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_133 :
    ltS1abbb_boxOk 6 ⟨14025, 14281, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_134 :
    ltS1abbb_boxOk 6 ⟨14281, 14537, 1024, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_135 :
    ltS1abbb_boxOk 6 ⟨14537, 14793, 1024, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_136 :
    ltS1abbb_boxOk 6 ⟨14793, 15049, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_137 :
    ltS1abbb_boxOk 6 ⟨15049, 15305, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_138 :
    ltS1abbb_boxOk 6 ⟨15305, 15561, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_139 :
    ltS1abbb_boxOk 6 ⟨15561, 15817, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_140 :
    ltS1abbb_boxOk 6 ⟨15817, 16073, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_141 :
    ltS1abbb_boxOk 6 ⟨16073, 16585, 1024, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_142 :
    ltS1abbb_boxOk 6 ⟨16585, 17097, 1024, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_143 :
    ltS1abbb_boxOk 6 ⟨17097, 17609, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_144 :
    ltS1abbb_boxOk 6 ⟨17609, 18121, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_145 :
    ltS1abbb_boxOk 6 ⟨18121, 18633, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_146 :
    ltS1abbb_boxOk 6 ⟨18633, 19145, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_147 :
    ltS1abbb_boxOk 6 ⟨19145, 19657, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_148 :
    ltS1abbb_boxOk 6 ⟨19657, 20169, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_149 :
    ltS1abbb_boxOk 6 ⟨20169, 20681, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_150 :
    ltS1abbb_boxOk 6 ⟨20681, 21193, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_151 :
    ltS1abbb_boxOk 6 ⟨21193, 21705, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_152 :
    ltS1abbb_boxOk 6 ⟨21705, 22729, 1024, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_153 :
    ltS1abbb_boxOk 6 ⟨22729, 23753, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_154 :
    ltS1abbb_boxOk 6 ⟨23753, 24777, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_155 :
    ltS1abbb_boxOk 6 ⟨24777, 25801, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_156 :
    ltS1abbb_boxOk 6 ⟨25801, 26825, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_157 :
    ltS1abbb_boxOk 6 ⟨26825, 27849, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_158 :
    ltS1abbb_boxOk 6 ⟨27849, 28873, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_159 :
    ltS1abbb_boxOk 6 ⟨28873, 29897, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_160 :
    ltS1abbb_boxOk 6 ⟨29897, 30921, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_161 :
    ltS1abbb_boxOk 6 ⟨30921, 31945, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_162 :
    ltS1abbb_boxOk 6 ⟨31945, 33993, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_163 :
    ltS1abbb_boxOk 6 ⟨33993, 36041, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_164 :
    ltS1abbb_boxOk 6 ⟨36041, 38089, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_165 :
    ltS1abbb_boxOk 6 ⟨76178, 79049, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_166 :
    ltS1abbb_boxOk 6 ⟨79049, 81920, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      6 40 1
      8105 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      6 40 1
      7 1 (ltS1abbb_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_59 <|
  hr
private theorem ltS1abbb_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      6 40 1
      11721 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      6 40 1
      8105 1024 (ltS1abbb_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_119 <|
  hr
private theorem ltS1abbb_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      6 40 1
      11721 1024 ltS1abbb_sp6_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp6_166 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abbb_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      6 40 1
      7 1 ltS1abbb_sp6_boxes = true :=
  ltS1abbb_sp6_ok_s0 <|
  ltS1abbb_sp6_ok_s1 <|
  ltS1abbb_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
