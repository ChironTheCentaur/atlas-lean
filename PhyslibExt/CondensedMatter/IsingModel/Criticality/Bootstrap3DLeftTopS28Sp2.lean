/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS28Core

/-!
# Single Spin Chunk 2 for `[0.505700, 0.505850] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS28` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS28_sp6_0 :
    ltS28_boxOk 6 ⟨3584, 3585, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_1 :
    ltS28_boxOk 6 ⟨3585, 3586, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_2 :
    ltS28_boxOk 6 ⟨3586, 3587, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_3 :
    ltS28_boxOk 6 ⟨3587, 3588, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_4 :
    ltS28_boxOk 6 ⟨7176, 7177, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_5 :
    ltS28_boxOk 6 ⟨7177, 7178, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_6 :
    ltS28_boxOk 6 ⟨7178, 7179, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_7 :
    ltS28_boxOk 6 ⟨7179, 7180, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_8 :
    ltS28_boxOk 6 ⟨7180, 7181, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_9 :
    ltS28_boxOk 6 ⟨7181, 7182, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_10 :
    ltS28_boxOk 6 ⟨7182, 7183, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_11 :
    ltS28_boxOk 6 ⟨7183, 7185, 1024, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_12 :
    ltS28_boxOk 6 ⟨7185, 7187, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_13 :
    ltS28_boxOk 6 ⟨7187, 7189, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_14 :
    ltS28_boxOk 6 ⟨7189, 7191, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_15 :
    ltS28_boxOk 6 ⟨7191, 7193, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_16 :
    ltS28_boxOk 6 ⟨7193, 7195, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_17 :
    ltS28_boxOk 6 ⟨7195, 7197, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_18 :
    ltS28_boxOk 6 ⟨7197, 7201, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_19 :
    ltS28_boxOk 6 ⟨7201, 7205, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_20 :
    ltS28_boxOk 6 ⟨7205, 7209, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_21 :
    ltS28_boxOk 6 ⟨7209, 7213, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_22 :
    ltS28_boxOk 6 ⟨7213, 7217, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_23 :
    ltS28_boxOk 6 ⟨7217, 7221, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_24 :
    ltS28_boxOk 6 ⟨7221, 7225, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_25 :
    ltS28_boxOk 6 ⟨7225, 7229, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_26 :
    ltS28_boxOk 6 ⟨7229, 7233, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_27 :
    ltS28_boxOk 6 ⟨7233, 7241, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_28 :
    ltS28_boxOk 6 ⟨7241, 7249, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_29 :
    ltS28_boxOk 6 ⟨7249, 7257, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_30 :
    ltS28_boxOk 6 ⟨7257, 7265, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_31 :
    ltS28_boxOk 6 ⟨7265, 7273, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_32 :
    ltS28_boxOk 6 ⟨7273, 7281, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_33 :
    ltS28_boxOk 6 ⟨7281, 7289, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_34 :
    ltS28_boxOk 6 ⟨7289, 7297, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_35 :
    ltS28_boxOk 6 ⟨7297, 7305, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_36 :
    ltS28_boxOk 6 ⟨7305, 7313, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_37 :
    ltS28_boxOk 6 ⟨7313, 7321, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_38 :
    ltS28_boxOk 6 ⟨7321, 7329, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_39 :
    ltS28_boxOk 6 ⟨7329, 7337, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_40 :
    ltS28_boxOk 6 ⟨7337, 7353, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_41 :
    ltS28_boxOk 6 ⟨7353, 7369, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_42 :
    ltS28_boxOk 6 ⟨7369, 7385, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_43 :
    ltS28_boxOk 6 ⟨7385, 7401, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_44 :
    ltS28_boxOk 6 ⟨7401, 7417, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_45 :
    ltS28_boxOk 6 ⟨7417, 7433, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_46 :
    ltS28_boxOk 6 ⟨7433, 7449, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_47 :
    ltS28_boxOk 6 ⟨7449, 7465, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_48 :
    ltS28_boxOk 6 ⟨7465, 7481, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_49 :
    ltS28_boxOk 6 ⟨7481, 7497, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_50 :
    ltS28_boxOk 6 ⟨7497, 7513, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_51 :
    ltS28_boxOk 6 ⟨7513, 7529, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_52 :
    ltS28_boxOk 6 ⟨7529, 7545, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_53 :
    ltS28_boxOk 6 ⟨7545, 7561, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_54 :
    ltS28_boxOk 6 ⟨7561, 7577, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_55 :
    ltS28_boxOk 6 ⟨7577, 7593, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_56 :
    ltS28_boxOk 6 ⟨7593, 7609, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_57 :
    ltS28_boxOk 6 ⟨7609, 7625, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_58 :
    ltS28_boxOk 6 ⟨7625, 7641, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_59 :
    ltS28_boxOk 6 ⟨7641, 7657, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_60 :
    ltS28_boxOk 6 ⟨7657, 7673, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_61 :
    ltS28_boxOk 6 ⟨7673, 7689, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_62 :
    ltS28_boxOk 6 ⟨7689, 7705, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_63 :
    ltS28_boxOk 6 ⟨7705, 7721, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_64 :
    ltS28_boxOk 6 ⟨7721, 7737, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_65 :
    ltS28_boxOk 6 ⟨7737, 7753, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_66 :
    ltS28_boxOk 6 ⟨7753, 7769, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_67 :
    ltS28_boxOk 6 ⟨7769, 7785, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_68 :
    ltS28_boxOk 6 ⟨7785, 7801, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_69 :
    ltS28_boxOk 6 ⟨7801, 7833, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_70 :
    ltS28_boxOk 6 ⟨7833, 7865, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_71 :
    ltS28_boxOk 6 ⟨7865, 7897, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_72 :
    ltS28_boxOk 6 ⟨7897, 7929, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_73 :
    ltS28_boxOk 6 ⟨7929, 7961, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_74 :
    ltS28_boxOk 6 ⟨7961, 7993, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_75 :
    ltS28_boxOk 6 ⟨7993, 8025, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_76 :
    ltS28_boxOk 6 ⟨8025, 8057, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_77 :
    ltS28_boxOk 6 ⟨8057, 8089, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_78 :
    ltS28_boxOk 6 ⟨8089, 8121, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_79 :
    ltS28_boxOk 6 ⟨8121, 8153, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_80 :
    ltS28_boxOk 6 ⟨8153, 8185, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_81 :
    ltS28_boxOk 6 ⟨8185, 8217, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_82 :
    ltS28_boxOk 6 ⟨8217, 8249, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_83 :
    ltS28_boxOk 6 ⟨8249, 8281, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_84 :
    ltS28_boxOk 6 ⟨8281, 8313, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_85 :
    ltS28_boxOk 6 ⟨8313, 8345, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_86 :
    ltS28_boxOk 6 ⟨8345, 8377, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_87 :
    ltS28_boxOk 6 ⟨8377, 8409, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_88 :
    ltS28_boxOk 6 ⟨8409, 8441, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_89 :
    ltS28_boxOk 6 ⟨8441, 8473, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_90 :
    ltS28_boxOk 6 ⟨8473, 8505, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_91 :
    ltS28_boxOk 6 ⟨8505, 8537, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_92 :
    ltS28_boxOk 6 ⟨8537, 8569, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_93 :
    ltS28_boxOk 6 ⟨8569, 8601, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_94 :
    ltS28_boxOk 6 ⟨8601, 8633, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_95 :
    ltS28_boxOk 6 ⟨8633, 8665, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_96 :
    ltS28_boxOk 6 ⟨8665, 8697, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_97 :
    ltS28_boxOk 6 ⟨8697, 8729, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_98 :
    ltS28_boxOk 6 ⟨8729, 8761, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_99 :
    ltS28_boxOk 6 ⟨8761, 8793, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_100 :
    ltS28_boxOk 6 ⟨8793, 8825, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_101 :
    ltS28_boxOk 6 ⟨8825, 8857, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_102 :
    ltS28_boxOk 6 ⟨8857, 8889, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_103 :
    ltS28_boxOk 6 ⟨8889, 8905, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_104 :
    ltS28_boxOk 6 ⟨8905, 8921, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_105 :
    ltS28_boxOk 6 ⟨8921, 8937, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_106 :
    ltS28_boxOk 6 ⟨8937, 8953, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_107 :
    ltS28_boxOk 6 ⟨8953, 8969, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_108 :
    ltS28_boxOk 6 ⟨8969, 8985, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_109 :
    ltS28_boxOk 6 ⟨8985, 9001, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_110 :
    ltS28_boxOk 6 ⟨9001, 9017, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_111 :
    ltS28_boxOk 6 ⟨9017, 9033, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_112 :
    ltS28_boxOk 6 ⟨9033, 9049, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_113 :
    ltS28_boxOk 6 ⟨9049, 9065, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_114 :
    ltS28_boxOk 6 ⟨9065, 9081, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_115 :
    ltS28_boxOk 6 ⟨9081, 9097, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_116 :
    ltS28_boxOk 6 ⟨9097, 9113, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_117 :
    ltS28_boxOk 6 ⟨9113, 9129, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_118 :
    ltS28_boxOk 6 ⟨9129, 9145, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_119 :
    ltS28_boxOk 6 ⟨9145, 9161, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_120 :
    ltS28_boxOk 6 ⟨9161, 9177, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_121 :
    ltS28_boxOk 6 ⟨9177, 9193, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_122 :
    ltS28_boxOk 6 ⟨9193, 9209, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_123 :
    ltS28_boxOk 6 ⟨9209, 9225, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_124 :
    ltS28_boxOk 6 ⟨9225, 9241, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_125 :
    ltS28_boxOk 6 ⟨9241, 9257, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_126 :
    ltS28_boxOk 6 ⟨9257, 9273, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_127 :
    ltS28_boxOk 6 ⟨9273, 9289, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_128 :
    ltS28_boxOk 6 ⟨9289, 9305, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_129 :
    ltS28_boxOk 6 ⟨9305, 9321, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_130 :
    ltS28_boxOk 6 ⟨9321, 9337, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_131 :
    ltS28_boxOk 6 ⟨9337, 9353, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_132 :
    ltS28_boxOk 6 ⟨9353, 9369, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_133 :
    ltS28_boxOk 6 ⟨9369, 9385, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_134 :
    ltS28_boxOk 6 ⟨9385, 9401, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_135 :
    ltS28_boxOk 6 ⟨9401, 9417, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_136 :
    ltS28_boxOk 6 ⟨9417, 9433, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_137 :
    ltS28_boxOk 6 ⟨9433, 9449, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_138 :
    ltS28_boxOk 6 ⟨9449, 9465, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_139 :
    ltS28_boxOk 6 ⟨9465, 9481, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_140 :
    ltS28_boxOk 6 ⟨9481, 9497, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_141 :
    ltS28_boxOk 6 ⟨9497, 9513, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_142 :
    ltS28_boxOk 6 ⟨9513, 9529, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_143 :
    ltS28_boxOk 6 ⟨9529, 9545, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_144 :
    ltS28_boxOk 6 ⟨9545, 9561, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_145 :
    ltS28_boxOk 6 ⟨9561, 9577, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_146 :
    ltS28_boxOk 6 ⟨9577, 9593, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_147 :
    ltS28_boxOk 6 ⟨9593, 9609, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_148 :
    ltS28_boxOk 6 ⟨9609, 9625, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_149 :
    ltS28_boxOk 6 ⟨9625, 9641, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_150 :
    ltS28_boxOk 6 ⟨9641, 9657, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_151 :
    ltS28_boxOk 6 ⟨9657, 9673, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_152 :
    ltS28_boxOk 6 ⟨9673, 9681, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_153 :
    ltS28_boxOk 6 ⟨9681, 9689, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_154 :
    ltS28_boxOk 6 ⟨9689, 9697, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_155 :
    ltS28_boxOk 6 ⟨9697, 9705, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_156 :
    ltS28_boxOk 6 ⟨9705, 9713, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_157 :
    ltS28_boxOk 6 ⟨9713, 9721, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_158 :
    ltS28_boxOk 6 ⟨9721, 9729, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_159 :
    ltS28_boxOk 6 ⟨9729, 9737, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_160 :
    ltS28_boxOk 6 ⟨9737, 9745, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_161 :
    ltS28_boxOk 6 ⟨9745, 9753, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_162 :
    ltS28_boxOk 6 ⟨9753, 9761, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_163 :
    ltS28_boxOk 6 ⟨9761, 9769, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_164 :
    ltS28_boxOk 6 ⟨9769, 9777, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_165 :
    ltS28_boxOk 6 ⟨9777, 9785, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_166 :
    ltS28_boxOk 6 ⟨9785, 9793, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_167 :
    ltS28_boxOk 6 ⟨9793, 9801, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_168 :
    ltS28_boxOk 6 ⟨9801, 9809, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_169 :
    ltS28_boxOk 6 ⟨9809, 9817, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_170 :
    ltS28_boxOk 6 ⟨9817, 9825, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_171 :
    ltS28_boxOk 6 ⟨9825, 9833, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_172 :
    ltS28_boxOk 6 ⟨9833, 9841, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_173 :
    ltS28_boxOk 6 ⟨9841, 9849, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_174 :
    ltS28_boxOk 6 ⟨9849, 9857, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_175 :
    ltS28_boxOk 6 ⟨9857, 9865, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_176 :
    ltS28_boxOk 6 ⟨9865, 9873, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_177 :
    ltS28_boxOk 6 ⟨9873, 9881, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_178 :
    ltS28_boxOk 6 ⟨9881, 9889, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_179 :
    ltS28_boxOk 6 ⟨9889, 9897, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_180 :
    ltS28_boxOk 6 ⟨9897, 9905, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_181 :
    ltS28_boxOk 6 ⟨9905, 9909, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_182 :
    ltS28_boxOk 6 ⟨9909, 9913, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_183 :
    ltS28_boxOk 6 ⟨9913, 9917, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_184 :
    ltS28_boxOk 6 ⟨9917, 9921, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_185 :
    ltS28_boxOk 6 ⟨9921, 9925, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_186 :
    ltS28_boxOk 6 ⟨9925, 9929, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_187 :
    ltS28_boxOk 6 ⟨9929, 9933, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_188 :
    ltS28_boxOk 6 ⟨9933, 9937, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_189 :
    ltS28_boxOk 6 ⟨9937, 9941, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_190 :
    ltS28_boxOk 6 ⟨9941, 9945, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_191 :
    ltS28_boxOk 6 ⟨9945, 9949, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_192 :
    ltS28_boxOk 6 ⟨9949, 9953, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_193 :
    ltS28_boxOk 6 ⟨9953, 9957, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_194 :
    ltS28_boxOk 6 ⟨9957, 9961, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_195 :
    ltS28_boxOk 6 ⟨9961, 9965, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_196 :
    ltS28_boxOk 6 ⟨9965, 9969, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_197 :
    ltS28_boxOk 6 ⟨9969, 9973, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_198 :
    ltS28_boxOk 6 ⟨9973, 9977, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_199 :
    ltS28_boxOk 6 ⟨9977, 9981, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_200 :
    ltS28_boxOk 6 ⟨9981, 9985, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_201 :
    ltS28_boxOk 6 ⟨9985, 9989, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_202 :
    ltS28_boxOk 6 ⟨9989, 9993, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_203 :
    ltS28_boxOk 6 ⟨9993, 9997, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_204 :
    ltS28_boxOk 6 ⟨9997, 10001, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_205 :
    ltS28_boxOk 6 ⟨10001, 10005, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_206 :
    ltS28_boxOk 6 ⟨10005, 10009, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_207 :
    ltS28_boxOk 6 ⟨10009, 10013, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_208 :
    ltS28_boxOk 6 ⟨10013, 10017, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_209 :
    ltS28_boxOk 6 ⟨10017, 10021, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_210 :
    ltS28_boxOk 6 ⟨10021, 10025, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_211 :
    ltS28_boxOk 6 ⟨10025, 10029, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_212 :
    ltS28_boxOk 6 ⟨10029, 10033, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_213 :
    ltS28_boxOk 6 ⟨10033, 10037, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_214 :
    ltS28_boxOk 6 ⟨10037, 10041, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_215 :
    ltS28_boxOk 6 ⟨10041, 10045, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_216 :
    ltS28_boxOk 6 ⟨10045, 10049, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_217 :
    ltS28_boxOk 6 ⟨10049, 10053, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_218 :
    ltS28_boxOk 6 ⟨10053, 10057, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_219 :
    ltS28_boxOk 6 ⟨10057, 10061, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_220 :
    ltS28_boxOk 6 ⟨10061, 10065, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_221 :
    ltS28_boxOk 6 ⟨10065, 10069, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_222 :
    ltS28_boxOk 6 ⟨10069, 10073, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_223 :
    ltS28_boxOk 6 ⟨10073, 10077, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_224 :
    ltS28_boxOk 6 ⟨10077, 10081, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_225 :
    ltS28_boxOk 6 ⟨10081, 10085, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_226 :
    ltS28_boxOk 6 ⟨10085, 10089, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_227 :
    ltS28_boxOk 6 ⟨10089, 10093, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_228 :
    ltS28_boxOk 6 ⟨10093, 10097, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_229 :
    ltS28_boxOk 6 ⟨10097, 10101, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_230 :
    ltS28_boxOk 6 ⟨10101, 10105, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_231 :
    ltS28_boxOk 6 ⟨10105, 10109, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_232 :
    ltS28_boxOk 6 ⟨10109, 10113, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_233 :
    ltS28_boxOk 6 ⟨10113, 10117, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_234 :
    ltS28_boxOk 6 ⟨10117, 10121, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_235 :
    ltS28_boxOk 6 ⟨10121, 10129, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_236 :
    ltS28_boxOk 6 ⟨10129, 10137, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_237 :
    ltS28_boxOk 6 ⟨10137, 10145, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_238 :
    ltS28_boxOk 6 ⟨10145, 10153, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_239 :
    ltS28_boxOk 6 ⟨10153, 10161, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_240 :
    ltS28_boxOk 6 ⟨10161, 10169, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_241 :
    ltS28_boxOk 6 ⟨10169, 10177, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_242 :
    ltS28_boxOk 6 ⟨10177, 10185, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_243 :
    ltS28_boxOk 6 ⟨10185, 10193, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_244 :
    ltS28_boxOk 6 ⟨10193, 10201, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_245 :
    ltS28_boxOk 6 ⟨10201, 10209, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_246 :
    ltS28_boxOk 6 ⟨10209, 10217, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_247 :
    ltS28_boxOk 6 ⟨10217, 10225, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_248 :
    ltS28_boxOk 6 ⟨10225, 10233, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_249 :
    ltS28_boxOk 6 ⟨10233, 10241, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_250 :
    ltS28_boxOk 6 ⟨10241, 10249, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_251 :
    ltS28_boxOk 6 ⟨10249, 10257, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_252 :
    ltS28_boxOk 6 ⟨10257, 10265, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_253 :
    ltS28_boxOk 6 ⟨10265, 10273, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_254 :
    ltS28_boxOk 6 ⟨10273, 10281, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_255 :
    ltS28_boxOk 6 ⟨10281, 10289, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_256 :
    ltS28_boxOk 6 ⟨10289, 10297, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_257 :
    ltS28_boxOk 6 ⟨10297, 10305, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_258 :
    ltS28_boxOk 6 ⟨10305, 10313, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_259 :
    ltS28_boxOk 6 ⟨10313, 10321, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_260 :
    ltS28_boxOk 6 ⟨10321, 10329, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_261 :
    ltS28_boxOk 6 ⟨10329, 10337, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_262 :
    ltS28_boxOk 6 ⟨10337, 10353, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_263 :
    ltS28_boxOk 6 ⟨10353, 10369, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_264 :
    ltS28_boxOk 6 ⟨10369, 10385, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_265 :
    ltS28_boxOk 6 ⟨10385, 10401, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_266 :
    ltS28_boxOk 6 ⟨10401, 10417, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_267 :
    ltS28_boxOk 6 ⟨10417, 10433, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_268 :
    ltS28_boxOk 6 ⟨10433, 10449, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_269 :
    ltS28_boxOk 6 ⟨10449, 10465, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_270 :
    ltS28_boxOk 6 ⟨10465, 10481, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_271 :
    ltS28_boxOk 6 ⟨10481, 10497, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_272 :
    ltS28_boxOk 6 ⟨10497, 10513, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_273 :
    ltS28_boxOk 6 ⟨10513, 10529, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_274 :
    ltS28_boxOk 6 ⟨10529, 10545, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_275 :
    ltS28_boxOk 6 ⟨10545, 10561, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_276 :
    ltS28_boxOk 6 ⟨10561, 10577, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_277 :
    ltS28_boxOk 6 ⟨10577, 10593, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_278 :
    ltS28_boxOk 6 ⟨10593, 10609, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_279 :
    ltS28_boxOk 6 ⟨10609, 10625, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_280 :
    ltS28_boxOk 6 ⟨10625, 10641, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_281 :
    ltS28_boxOk 6 ⟨10641, 10657, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_282 :
    ltS28_boxOk 6 ⟨10657, 10673, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_283 :
    ltS28_boxOk 6 ⟨10673, 10689, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_284 :
    ltS28_boxOk 6 ⟨10689, 10705, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_285 :
    ltS28_boxOk 6 ⟨10705, 10721, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_286 :
    ltS28_boxOk 6 ⟨10721, 10737, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_287 :
    ltS28_boxOk 6 ⟨10737, 10753, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_288 :
    ltS28_boxOk 6 ⟨10753, 10769, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_289 :
    ltS28_boxOk 6 ⟨10769, 10785, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_290 :
    ltS28_boxOk 6 ⟨10785, 10801, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_291 :
    ltS28_boxOk 6 ⟨10801, 10817, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_292 :
    ltS28_boxOk 6 ⟨10817, 10833, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_293 :
    ltS28_boxOk 6 ⟨10833, 10849, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_294 :
    ltS28_boxOk 6 ⟨10849, 10865, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_295 :
    ltS28_boxOk 6 ⟨10865, 10881, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_296 :
    ltS28_boxOk 6 ⟨10881, 10913, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_297 :
    ltS28_boxOk 6 ⟨10913, 10945, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_298 :
    ltS28_boxOk 6 ⟨10945, 10977, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_299 :
    ltS28_boxOk 6 ⟨10977, 11009, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_300 :
    ltS28_boxOk 6 ⟨11009, 11041, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_301 :
    ltS28_boxOk 6 ⟨11041, 11073, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_302 :
    ltS28_boxOk 6 ⟨11073, 11105, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_303 :
    ltS28_boxOk 6 ⟨11105, 11137, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_304 :
    ltS28_boxOk 6 ⟨11137, 11169, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_305 :
    ltS28_boxOk 6 ⟨11169, 11201, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_306 :
    ltS28_boxOk 6 ⟨11201, 11233, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_307 :
    ltS28_boxOk 6 ⟨11233, 11265, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_308 :
    ltS28_boxOk 6 ⟨11265, 11297, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_309 :
    ltS28_boxOk 6 ⟨11297, 11329, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_310 :
    ltS28_boxOk 6 ⟨11329, 11361, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_311 :
    ltS28_boxOk 6 ⟨11361, 11393, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_312 :
    ltS28_boxOk 6 ⟨11393, 11425, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_313 :
    ltS28_boxOk 6 ⟨11425, 11457, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_314 :
    ltS28_boxOk 6 ⟨11457, 11489, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_315 :
    ltS28_boxOk 6 ⟨11489, 11521, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_316 :
    ltS28_boxOk 6 ⟨11521, 11553, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_317 :
    ltS28_boxOk 6 ⟨11553, 11585, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_318 :
    ltS28_boxOk 6 ⟨11585, 11617, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_319 :
    ltS28_boxOk 6 ⟨11617, 11649, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_320 :
    ltS28_boxOk 6 ⟨11649, 11681, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_321 :
    ltS28_boxOk 6 ⟨11681, 11713, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_322 :
    ltS28_boxOk 6 ⟨11713, 11745, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_323 :
    ltS28_boxOk 6 ⟨11745, 11777, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_324 :
    ltS28_boxOk 6 ⟨11777, 11809, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_325 :
    ltS28_boxOk 6 ⟨11809, 11841, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_326 :
    ltS28_boxOk 6 ⟨11841, 11873, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_327 :
    ltS28_boxOk 6 ⟨11873, 11905, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_328 :
    ltS28_boxOk 6 ⟨11905, 11937, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_329 :
    ltS28_boxOk 6 ⟨11937, 11969, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_330 :
    ltS28_boxOk 6 ⟨11969, 12001, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_331 :
    ltS28_boxOk 6 ⟨12001, 12033, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_332 :
    ltS28_boxOk 6 ⟨12033, 12065, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_333 :
    ltS28_boxOk 6 ⟨12065, 12097, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_334 :
    ltS28_boxOk 6 ⟨12097, 12129, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_335 :
    ltS28_boxOk 6 ⟨12129, 12193, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_336 :
    ltS28_boxOk 6 ⟨12193, 12257, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_337 :
    ltS28_boxOk 6 ⟨12257, 12321, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_338 :
    ltS28_boxOk 6 ⟨12321, 12385, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_339 :
    ltS28_boxOk 6 ⟨12385, 12449, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_340 :
    ltS28_boxOk 6 ⟨12449, 12513, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_341 :
    ltS28_boxOk 6 ⟨12513, 12577, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_342 :
    ltS28_boxOk 6 ⟨12577, 12641, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_343 :
    ltS28_boxOk 6 ⟨12641, 12705, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_344 :
    ltS28_boxOk 6 ⟨12705, 12769, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_345 :
    ltS28_boxOk 6 ⟨12769, 12833, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_346 :
    ltS28_boxOk 6 ⟨12833, 12897, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_347 :
    ltS28_boxOk 6 ⟨12897, 12961, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_348 :
    ltS28_boxOk 6 ⟨12961, 13025, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_349 :
    ltS28_boxOk 6 ⟨13025, 13089, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_350 :
    ltS28_boxOk 6 ⟨13089, 13153, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_351 :
    ltS28_boxOk 6 ⟨13153, 13217, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_352 :
    ltS28_boxOk 6 ⟨13217, 13281, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_353 :
    ltS28_boxOk 6 ⟨13281, 13345, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_354 :
    ltS28_boxOk 6 ⟨13345, 13409, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_355 :
    ltS28_boxOk 6 ⟨13409, 13473, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_356 :
    ltS28_boxOk 6 ⟨13473, 13537, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_357 :
    ltS28_boxOk 6 ⟨13537, 13601, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_358 :
    ltS28_boxOk 6 ⟨13601, 13665, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_359 :
    ltS28_boxOk 6 ⟨13665, 13729, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_360 :
    ltS28_boxOk 6 ⟨13729, 13793, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_361 :
    ltS28_boxOk 6 ⟨13793, 13857, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_362 :
    ltS28_boxOk 6 ⟨13857, 13921, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_363 :
    ltS28_boxOk 6 ⟨13921, 13985, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_364 :
    ltS28_boxOk 6 ⟨13985, 14049, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_365 :
    ltS28_boxOk 6 ⟨14049, 14113, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_366 :
    ltS28_boxOk 6 ⟨14113, 14177, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_367 :
    ltS28_boxOk 6 ⟨14177, 14241, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_368 :
    ltS28_boxOk 6 ⟨14241, 14305, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_369 :
    ltS28_boxOk 6 ⟨14305, 14433, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_370 :
    ltS28_boxOk 6 ⟨14433, 14561, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_371 :
    ltS28_boxOk 6 ⟨14561, 14689, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_372 :
    ltS28_boxOk 6 ⟨14689, 14817, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_373 :
    ltS28_boxOk 6 ⟨14817, 14945, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_374 :
    ltS28_boxOk 6 ⟨14945, 15073, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_375 :
    ltS28_boxOk 6 ⟨15073, 15201, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_376 :
    ltS28_boxOk 6 ⟨15201, 15329, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_377 :
    ltS28_boxOk 6 ⟨15329, 15457, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_378 :
    ltS28_boxOk 6 ⟨15457, 15585, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_379 :
    ltS28_boxOk 6 ⟨15585, 15713, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_380 :
    ltS28_boxOk 6 ⟨15713, 15841, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_381 :
    ltS28_boxOk 6 ⟨15841, 15969, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_382 :
    ltS28_boxOk 6 ⟨15969, 16097, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_383 :
    ltS28_boxOk 6 ⟨16097, 16225, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_384 :
    ltS28_boxOk 6 ⟨16225, 16353, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_385 :
    ltS28_boxOk 6 ⟨16353, 16481, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_386 :
    ltS28_boxOk 6 ⟨16481, 16609, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_387 :
    ltS28_boxOk 6 ⟨16609, 16737, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_388 :
    ltS28_boxOk 6 ⟨16737, 16865, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_389 :
    ltS28_boxOk 6 ⟨16865, 16993, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_390 :
    ltS28_boxOk 6 ⟨16993, 17121, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_391 :
    ltS28_boxOk 6 ⟨17121, 17249, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_392 :
    ltS28_boxOk 6 ⟨17249, 17377, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_393 :
    ltS28_boxOk 6 ⟨17377, 17505, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_394 :
    ltS28_boxOk 6 ⟨17505, 17633, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_395 :
    ltS28_boxOk 6 ⟨17633, 17761, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_396 :
    ltS28_boxOk 6 ⟨17761, 18017, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_397 :
    ltS28_boxOk 6 ⟨18017, 18273, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_398 :
    ltS28_boxOk 6 ⟨18273, 18529, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_399 :
    ltS28_boxOk 6 ⟨18529, 18785, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_400 :
    ltS28_boxOk 6 ⟨18785, 19041, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_401 :
    ltS28_boxOk 6 ⟨19041, 19297, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_402 :
    ltS28_boxOk 6 ⟨19297, 19553, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_403 :
    ltS28_boxOk 6 ⟨19553, 19809, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_404 :
    ltS28_boxOk 6 ⟨19809, 20065, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_405 :
    ltS28_boxOk 6 ⟨20065, 20321, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_406 :
    ltS28_boxOk 6 ⟨20321, 20577, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_407 :
    ltS28_boxOk 6 ⟨20577, 20833, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_408 :
    ltS28_boxOk 6 ⟨20833, 21089, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_409 :
    ltS28_boxOk 6 ⟨21089, 21345, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_410 :
    ltS28_boxOk 6 ⟨21345, 21601, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_411 :
    ltS28_boxOk 6 ⟨21601, 21857, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_412 :
    ltS28_boxOk 6 ⟨21857, 22113, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_413 :
    ltS28_boxOk 6 ⟨22113, 22369, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_414 :
    ltS28_boxOk 6 ⟨22369, 22625, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_415 :
    ltS28_boxOk 6 ⟨22625, 22881, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_416 :
    ltS28_boxOk 6 ⟨22881, 23137, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_417 :
    ltS28_boxOk 6 ⟨23137, 23393, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_418 :
    ltS28_boxOk 6 ⟨23393, 23649, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_419 :
    ltS28_boxOk 6 ⟨23649, 24161, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_420 :
    ltS28_boxOk 6 ⟨24161, 24673, 1024, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_421 :
    ltS28_boxOk 6 ⟨24673, 25185, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_422 :
    ltS28_boxOk 6 ⟨25185, 25697, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_423 :
    ltS28_boxOk 6 ⟨25697, 26209, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_424 :
    ltS28_boxOk 6 ⟨26209, 26721, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_425 :
    ltS28_boxOk 6 ⟨26721, 27233, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_426 :
    ltS28_boxOk 6 ⟨27233, 27745, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_427 :
    ltS28_boxOk 6 ⟨27745, 28257, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_428 :
    ltS28_boxOk 6 ⟨28257, 28769, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_429 :
    ltS28_boxOk 6 ⟨28769, 29281, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_430 :
    ltS28_boxOk 6 ⟨29281, 29793, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_431 :
    ltS28_boxOk 6 ⟨29793, 30305, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_432 :
    ltS28_boxOk 6 ⟨30305, 30817, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_433 :
    ltS28_boxOk 6 ⟨30817, 31329, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_434 :
    ltS28_boxOk 6 ⟨31329, 31841, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_435 :
    ltS28_boxOk 6 ⟨31841, 32353, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_436 :
    ltS28_boxOk 6 ⟨32353, 32865, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_437 :
    ltS28_boxOk 6 ⟨32865, 33377, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_438 :
    ltS28_boxOk 6 ⟨33377, 33889, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_439 :
    ltS28_boxOk 6 ⟨33889, 34401, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_440 :
    ltS28_boxOk 6 ⟨34401, 35425, 1024, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_441 :
    ltS28_boxOk 6 ⟨35425, 36449, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_442 :
    ltS28_boxOk 6 ⟨36449, 37473, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_443 :
    ltS28_boxOk 6 ⟨37473, 38497, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_444 :
    ltS28_boxOk 6 ⟨38497, 39521, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_445 :
    ltS28_boxOk 6 ⟨39521, 40545, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_446 :
    ltS28_boxOk 6 ⟨40545, 41569, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_447 :
    ltS28_boxOk 6 ⟨41569, 42593, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_448 :
    ltS28_boxOk 6 ⟨42593, 43617, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_449 :
    ltS28_boxOk 6 ⟨43617, 44641, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_450 :
    ltS28_boxOk 6 ⟨44641, 45665, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_451 :
    ltS28_boxOk 6 ⟨45665, 46689, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_452 :
    ltS28_boxOk 6 ⟨46689, 47713, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_453 :
    ltS28_boxOk 6 ⟨47713, 48737, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_454 :
    ltS28_boxOk 6 ⟨48737, 49761, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_455 :
    ltS28_boxOk 6 ⟨49761, 50785, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_456 :
    ltS28_boxOk 6 ⟨50785, 51809, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_457 :
    ltS28_boxOk 6 ⟨51809, 52833, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_458 :
    ltS28_boxOk 6 ⟨52833, 53857, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_459 :
    ltS28_boxOk 6 ⟨53857, 54881, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_460 :
    ltS28_boxOk 6 ⟨54881, 55905, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_461 :
    ltS28_boxOk 6 ⟨55905, 57953, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_462 :
    ltS28_boxOk 6 ⟨115906, 119393, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_463 :
    ltS28_boxOk 6 ⟨119393, 122880, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS28_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      7657 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      7 1 (ltS28_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_59 <|
  hr
private theorem ltS28_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      9161 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      7657 1024 (ltS28_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_119 <|
  hr
private theorem ltS28_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      9897 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      9161 1024 (ltS28_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_179 <|
  hr
private theorem ltS28_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      10161 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      9897 1024 (ltS28_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_239 <|
  hr
private theorem ltS28_sp6_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      11009 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      10161 1024 (ltS28_sp6_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_299 <|
  hr
private theorem ltS28_sp6_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      13729 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      11009 1024 (ltS28_sp6_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_359 <|
  hr
private theorem ltS28_sp6_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      24161 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      13729 1024 (ltS28_sp6_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_419 <|
  hr
private theorem ltS28_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      24161 1024 ltS28_sp6_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS28_sp6_463 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS28_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS28_m11 ltS28_m11Col ltS28_hsI
      6 60 1
      7 1 ltS28_sp6_boxes = true :=
  ltS28_sp6_ok_s0 <|
  ltS28_sp6_ok_s1 <|
  ltS28_sp6_ok_s2 <|
  ltS28_sp6_ok_s3 <|
  ltS28_sp6_ok_s4 <|
  ltS28_sp6_ok_s5 <|
  ltS28_sp6_ok_s6 <|
  ltS28_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
