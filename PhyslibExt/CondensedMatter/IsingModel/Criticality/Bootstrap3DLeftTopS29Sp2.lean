/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS29Core

/-!
# Single Spin Chunk 2 for `[0.505850, 0.505940] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS29` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS29_sp6_0 :
    ltS29_boxOk 6 ⟨3584, 3585, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_1 :
    ltS29_boxOk 6 ⟨3585, 3586, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_2 :
    ltS29_boxOk 6 ⟨3586, 3587, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_3 :
    ltS29_boxOk 6 ⟨7174, 7175, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_4 :
    ltS29_boxOk 6 ⟨7175, 7176, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_5 :
    ltS29_boxOk 6 ⟨7176, 7177, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_6 :
    ltS29_boxOk 6 ⟨7177, 7178, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_7 :
    ltS29_boxOk 6 ⟨7178, 7179, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_8 :
    ltS29_boxOk 6 ⟨7179, 7180, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_9 :
    ltS29_boxOk 6 ⟨7180, 7181, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_10 :
    ltS29_boxOk 6 ⟨7181, 7182, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_11 :
    ltS29_boxOk 6 ⟨7182, 7183, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_12 :
    ltS29_boxOk 6 ⟨7183, 7184, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_13 :
    ltS29_boxOk 6 ⟨7184, 7185, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_14 :
    ltS29_boxOk 6 ⟨7185, 7187, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_15 :
    ltS29_boxOk 6 ⟨7187, 7189, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_16 :
    ltS29_boxOk 6 ⟨7189, 7191, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_17 :
    ltS29_boxOk 6 ⟨7191, 7193, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_18 :
    ltS29_boxOk 6 ⟨7193, 7195, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_19 :
    ltS29_boxOk 6 ⟨7195, 7197, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_20 :
    ltS29_boxOk 6 ⟨7197, 7201, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_21 :
    ltS29_boxOk 6 ⟨7201, 7205, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_22 :
    ltS29_boxOk 6 ⟨7205, 7209, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_23 :
    ltS29_boxOk 6 ⟨7209, 7213, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_24 :
    ltS29_boxOk 6 ⟨7213, 7217, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_25 :
    ltS29_boxOk 6 ⟨7217, 7221, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_26 :
    ltS29_boxOk 6 ⟨7221, 7225, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_27 :
    ltS29_boxOk 6 ⟨7225, 7229, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_28 :
    ltS29_boxOk 6 ⟨7229, 7233, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_29 :
    ltS29_boxOk 6 ⟨7233, 7241, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_30 :
    ltS29_boxOk 6 ⟨7241, 7249, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_31 :
    ltS29_boxOk 6 ⟨7249, 7257, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_32 :
    ltS29_boxOk 6 ⟨7257, 7265, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_33 :
    ltS29_boxOk 6 ⟨7265, 7273, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_34 :
    ltS29_boxOk 6 ⟨7273, 7281, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_35 :
    ltS29_boxOk 6 ⟨7281, 7289, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_36 :
    ltS29_boxOk 6 ⟨7289, 7297, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_37 :
    ltS29_boxOk 6 ⟨7297, 7305, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_38 :
    ltS29_boxOk 6 ⟨7305, 7313, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_39 :
    ltS29_boxOk 6 ⟨7313, 7321, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_40 :
    ltS29_boxOk 6 ⟨7321, 7329, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_41 :
    ltS29_boxOk 6 ⟨7329, 7337, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_42 :
    ltS29_boxOk 6 ⟨7337, 7353, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_43 :
    ltS29_boxOk 6 ⟨7353, 7369, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_44 :
    ltS29_boxOk 6 ⟨7369, 7385, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_45 :
    ltS29_boxOk 6 ⟨7385, 7401, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_46 :
    ltS29_boxOk 6 ⟨7401, 7417, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_47 :
    ltS29_boxOk 6 ⟨7417, 7433, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_48 :
    ltS29_boxOk 6 ⟨7433, 7449, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_49 :
    ltS29_boxOk 6 ⟨7449, 7465, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_50 :
    ltS29_boxOk 6 ⟨7465, 7481, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_51 :
    ltS29_boxOk 6 ⟨7481, 7497, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_52 :
    ltS29_boxOk 6 ⟨7497, 7513, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_53 :
    ltS29_boxOk 6 ⟨7513, 7529, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_54 :
    ltS29_boxOk 6 ⟨7529, 7545, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_55 :
    ltS29_boxOk 6 ⟨7545, 7561, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_56 :
    ltS29_boxOk 6 ⟨7561, 7577, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_57 :
    ltS29_boxOk 6 ⟨7577, 7593, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_58 :
    ltS29_boxOk 6 ⟨7593, 7609, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_59 :
    ltS29_boxOk 6 ⟨7609, 7625, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_60 :
    ltS29_boxOk 6 ⟨7625, 7641, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_61 :
    ltS29_boxOk 6 ⟨7641, 7657, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_62 :
    ltS29_boxOk 6 ⟨7657, 7673, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_63 :
    ltS29_boxOk 6 ⟨7673, 7689, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_64 :
    ltS29_boxOk 6 ⟨7689, 7705, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_65 :
    ltS29_boxOk 6 ⟨7705, 7721, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_66 :
    ltS29_boxOk 6 ⟨7721, 7737, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_67 :
    ltS29_boxOk 6 ⟨7737, 7753, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_68 :
    ltS29_boxOk 6 ⟨7753, 7769, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_69 :
    ltS29_boxOk 6 ⟨7769, 7785, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_70 :
    ltS29_boxOk 6 ⟨7785, 7801, 1024, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_71 :
    ltS29_boxOk 6 ⟨7801, 7833, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_72 :
    ltS29_boxOk 6 ⟨7833, 7865, 1024, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_73 :
    ltS29_boxOk 6 ⟨7865, 7897, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_74 :
    ltS29_boxOk 6 ⟨7897, 7929, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_75 :
    ltS29_boxOk 6 ⟨7929, 7961, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_76 :
    ltS29_boxOk 6 ⟨7961, 7993, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_77 :
    ltS29_boxOk 6 ⟨7993, 8025, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_78 :
    ltS29_boxOk 6 ⟨8025, 8057, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_79 :
    ltS29_boxOk 6 ⟨8057, 8089, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_80 :
    ltS29_boxOk 6 ⟨8089, 8121, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_81 :
    ltS29_boxOk 6 ⟨8121, 8153, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_82 :
    ltS29_boxOk 6 ⟨8153, 8185, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_83 :
    ltS29_boxOk 6 ⟨8185, 8217, 1024, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_84 :
    ltS29_boxOk 6 ⟨8217, 8249, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_85 :
    ltS29_boxOk 6 ⟨8249, 8281, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_86 :
    ltS29_boxOk 6 ⟨8281, 8313, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_87 :
    ltS29_boxOk 6 ⟨8313, 8345, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_88 :
    ltS29_boxOk 6 ⟨8345, 8377, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_89 :
    ltS29_boxOk 6 ⟨8377, 8409, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_90 :
    ltS29_boxOk 6 ⟨8409, 8441, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_91 :
    ltS29_boxOk 6 ⟨8441, 8473, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_92 :
    ltS29_boxOk 6 ⟨8473, 8505, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_93 :
    ltS29_boxOk 6 ⟨8505, 8537, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_94 :
    ltS29_boxOk 6 ⟨8537, 8569, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_95 :
    ltS29_boxOk 6 ⟨8569, 8601, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_96 :
    ltS29_boxOk 6 ⟨8601, 8633, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_97 :
    ltS29_boxOk 6 ⟨8633, 8665, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_98 :
    ltS29_boxOk 6 ⟨8665, 8697, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_99 :
    ltS29_boxOk 6 ⟨8697, 8729, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_100 :
    ltS29_boxOk 6 ⟨8729, 8761, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_101 :
    ltS29_boxOk 6 ⟨8761, 8793, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_102 :
    ltS29_boxOk 6 ⟨8793, 8825, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_103 :
    ltS29_boxOk 6 ⟨8825, 8857, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_104 :
    ltS29_boxOk 6 ⟨8857, 8889, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_105 :
    ltS29_boxOk 6 ⟨8889, 8905, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_106 :
    ltS29_boxOk 6 ⟨8905, 8921, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_107 :
    ltS29_boxOk 6 ⟨8921, 8937, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_108 :
    ltS29_boxOk 6 ⟨8937, 8953, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_109 :
    ltS29_boxOk 6 ⟨8953, 8969, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_110 :
    ltS29_boxOk 6 ⟨8969, 8985, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_111 :
    ltS29_boxOk 6 ⟨8985, 9001, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_112 :
    ltS29_boxOk 6 ⟨9001, 9017, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_113 :
    ltS29_boxOk 6 ⟨9017, 9033, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_114 :
    ltS29_boxOk 6 ⟨9033, 9049, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_115 :
    ltS29_boxOk 6 ⟨9049, 9065, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_116 :
    ltS29_boxOk 6 ⟨9065, 9081, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_117 :
    ltS29_boxOk 6 ⟨9081, 9097, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_118 :
    ltS29_boxOk 6 ⟨9097, 9113, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_119 :
    ltS29_boxOk 6 ⟨9113, 9129, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_120 :
    ltS29_boxOk 6 ⟨9129, 9145, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_121 :
    ltS29_boxOk 6 ⟨9145, 9161, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_122 :
    ltS29_boxOk 6 ⟨9161, 9177, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_123 :
    ltS29_boxOk 6 ⟨9177, 9193, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_124 :
    ltS29_boxOk 6 ⟨9193, 9209, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_125 :
    ltS29_boxOk 6 ⟨9209, 9225, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_126 :
    ltS29_boxOk 6 ⟨9225, 9241, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_127 :
    ltS29_boxOk 6 ⟨9241, 9257, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_128 :
    ltS29_boxOk 6 ⟨9257, 9273, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_129 :
    ltS29_boxOk 6 ⟨9273, 9289, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_130 :
    ltS29_boxOk 6 ⟨9289, 9305, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_131 :
    ltS29_boxOk 6 ⟨9305, 9321, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_132 :
    ltS29_boxOk 6 ⟨9321, 9337, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_133 :
    ltS29_boxOk 6 ⟨9337, 9353, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_134 :
    ltS29_boxOk 6 ⟨9353, 9369, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_135 :
    ltS29_boxOk 6 ⟨9369, 9385, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_136 :
    ltS29_boxOk 6 ⟨9385, 9401, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_137 :
    ltS29_boxOk 6 ⟨9401, 9417, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_138 :
    ltS29_boxOk 6 ⟨9417, 9433, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_139 :
    ltS29_boxOk 6 ⟨9433, 9449, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_140 :
    ltS29_boxOk 6 ⟨9449, 9465, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_141 :
    ltS29_boxOk 6 ⟨9465, 9481, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_142 :
    ltS29_boxOk 6 ⟨9481, 9497, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_143 :
    ltS29_boxOk 6 ⟨9497, 9513, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_144 :
    ltS29_boxOk 6 ⟨9513, 9529, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_145 :
    ltS29_boxOk 6 ⟨9529, 9545, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_146 :
    ltS29_boxOk 6 ⟨9545, 9561, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_147 :
    ltS29_boxOk 6 ⟨9561, 9577, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_148 :
    ltS29_boxOk 6 ⟨9577, 9593, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_149 :
    ltS29_boxOk 6 ⟨9593, 9609, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_150 :
    ltS29_boxOk 6 ⟨9609, 9625, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_151 :
    ltS29_boxOk 6 ⟨9625, 9641, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_152 :
    ltS29_boxOk 6 ⟨9641, 9657, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_153 :
    ltS29_boxOk 6 ⟨9657, 9673, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_154 :
    ltS29_boxOk 6 ⟨9673, 9681, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_155 :
    ltS29_boxOk 6 ⟨9681, 9689, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_156 :
    ltS29_boxOk 6 ⟨9689, 9697, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_157 :
    ltS29_boxOk 6 ⟨9697, 9705, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_158 :
    ltS29_boxOk 6 ⟨9705, 9713, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_159 :
    ltS29_boxOk 6 ⟨9713, 9721, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_160 :
    ltS29_boxOk 6 ⟨9721, 9729, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_161 :
    ltS29_boxOk 6 ⟨9729, 9737, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_162 :
    ltS29_boxOk 6 ⟨9737, 9745, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_163 :
    ltS29_boxOk 6 ⟨9745, 9753, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_164 :
    ltS29_boxOk 6 ⟨9753, 9761, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_165 :
    ltS29_boxOk 6 ⟨9761, 9769, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_166 :
    ltS29_boxOk 6 ⟨9769, 9777, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_167 :
    ltS29_boxOk 6 ⟨9777, 9785, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_168 :
    ltS29_boxOk 6 ⟨9785, 9793, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_169 :
    ltS29_boxOk 6 ⟨9793, 9801, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_170 :
    ltS29_boxOk 6 ⟨9801, 9809, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_171 :
    ltS29_boxOk 6 ⟨9809, 9817, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_172 :
    ltS29_boxOk 6 ⟨9817, 9825, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_173 :
    ltS29_boxOk 6 ⟨9825, 9833, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_174 :
    ltS29_boxOk 6 ⟨9833, 9841, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_175 :
    ltS29_boxOk 6 ⟨9841, 9849, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_176 :
    ltS29_boxOk 6 ⟨9849, 9857, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_177 :
    ltS29_boxOk 6 ⟨9857, 9865, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_178 :
    ltS29_boxOk 6 ⟨9865, 9873, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_179 :
    ltS29_boxOk 6 ⟨9873, 9881, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_180 :
    ltS29_boxOk 6 ⟨9881, 9889, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_181 :
    ltS29_boxOk 6 ⟨9889, 9897, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_182 :
    ltS29_boxOk 6 ⟨9897, 9905, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_183 :
    ltS29_boxOk 6 ⟨9905, 9909, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_184 :
    ltS29_boxOk 6 ⟨9909, 9913, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_185 :
    ltS29_boxOk 6 ⟨9913, 9917, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_186 :
    ltS29_boxOk 6 ⟨9917, 9921, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_187 :
    ltS29_boxOk 6 ⟨9921, 9925, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_188 :
    ltS29_boxOk 6 ⟨9925, 9929, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_189 :
    ltS29_boxOk 6 ⟨9929, 9933, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_190 :
    ltS29_boxOk 6 ⟨9933, 9937, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_191 :
    ltS29_boxOk 6 ⟨9937, 9941, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_192 :
    ltS29_boxOk 6 ⟨9941, 9945, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_193 :
    ltS29_boxOk 6 ⟨9945, 9949, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_194 :
    ltS29_boxOk 6 ⟨9949, 9953, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_195 :
    ltS29_boxOk 6 ⟨9953, 9957, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_196 :
    ltS29_boxOk 6 ⟨9957, 9961, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_197 :
    ltS29_boxOk 6 ⟨9961, 9965, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_198 :
    ltS29_boxOk 6 ⟨9965, 9969, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_199 :
    ltS29_boxOk 6 ⟨9969, 9973, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_200 :
    ltS29_boxOk 6 ⟨9973, 9977, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_201 :
    ltS29_boxOk 6 ⟨9977, 9981, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_202 :
    ltS29_boxOk 6 ⟨9981, 9985, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_203 :
    ltS29_boxOk 6 ⟨9985, 9989, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_204 :
    ltS29_boxOk 6 ⟨9989, 9993, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_205 :
    ltS29_boxOk 6 ⟨9993, 9997, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_206 :
    ltS29_boxOk 6 ⟨9997, 10001, 1024, 26, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_207 :
    ltS29_boxOk 6 ⟨10001, 10003, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_208 :
    ltS29_boxOk 6 ⟨10003, 10005, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_209 :
    ltS29_boxOk 6 ⟨10005, 10007, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_210 :
    ltS29_boxOk 6 ⟨10007, 10009, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_211 :
    ltS29_boxOk 6 ⟨10009, 10011, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_212 :
    ltS29_boxOk 6 ⟨10011, 10013, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_213 :
    ltS29_boxOk 6 ⟨10013, 10015, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_214 :
    ltS29_boxOk 6 ⟨10015, 10017, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_215 :
    ltS29_boxOk 6 ⟨10017, 10019, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_216 :
    ltS29_boxOk 6 ⟨10019, 10021, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_217 :
    ltS29_boxOk 6 ⟨10021, 10023, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_218 :
    ltS29_boxOk 6 ⟨10023, 10025, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_219 :
    ltS29_boxOk 6 ⟨10025, 10027, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_220 :
    ltS29_boxOk 6 ⟨10027, 10029, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_221 :
    ltS29_boxOk 6 ⟨10029, 10031, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_222 :
    ltS29_boxOk 6 ⟨10031, 10035, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_223 :
    ltS29_boxOk 6 ⟨10035, 10039, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_224 :
    ltS29_boxOk 6 ⟨10039, 10043, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_225 :
    ltS29_boxOk 6 ⟨10043, 10047, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_226 :
    ltS29_boxOk 6 ⟨10047, 10051, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_227 :
    ltS29_boxOk 6 ⟨10051, 10055, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_228 :
    ltS29_boxOk 6 ⟨10055, 10059, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_229 :
    ltS29_boxOk 6 ⟨10059, 10063, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_230 :
    ltS29_boxOk 6 ⟨10063, 10067, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_231 :
    ltS29_boxOk 6 ⟨10067, 10071, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_232 :
    ltS29_boxOk 6 ⟨10071, 10075, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_233 :
    ltS29_boxOk 6 ⟨10075, 10079, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_234 :
    ltS29_boxOk 6 ⟨10079, 10083, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_235 :
    ltS29_boxOk 6 ⟨10083, 10087, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_236 :
    ltS29_boxOk 6 ⟨10087, 10091, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_237 :
    ltS29_boxOk 6 ⟨10091, 10095, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_238 :
    ltS29_boxOk 6 ⟨10095, 10099, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_239 :
    ltS29_boxOk 6 ⟨10099, 10103, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_240 :
    ltS29_boxOk 6 ⟨10103, 10107, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_241 :
    ltS29_boxOk 6 ⟨10107, 10111, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_242 :
    ltS29_boxOk 6 ⟨10111, 10115, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_243 :
    ltS29_boxOk 6 ⟨10115, 10119, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_244 :
    ltS29_boxOk 6 ⟨10119, 10123, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_245 :
    ltS29_boxOk 6 ⟨10123, 10127, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_246 :
    ltS29_boxOk 6 ⟨10127, 10135, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_247 :
    ltS29_boxOk 6 ⟨10135, 10143, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_248 :
    ltS29_boxOk 6 ⟨10143, 10151, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_249 :
    ltS29_boxOk 6 ⟨10151, 10159, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_250 :
    ltS29_boxOk 6 ⟨10159, 10167, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_251 :
    ltS29_boxOk 6 ⟨10167, 10175, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_252 :
    ltS29_boxOk 6 ⟨10175, 10183, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_253 :
    ltS29_boxOk 6 ⟨10183, 10191, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_254 :
    ltS29_boxOk 6 ⟨10191, 10199, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_255 :
    ltS29_boxOk 6 ⟨10199, 10207, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_256 :
    ltS29_boxOk 6 ⟨10207, 10215, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_257 :
    ltS29_boxOk 6 ⟨10215, 10223, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_258 :
    ltS29_boxOk 6 ⟨10223, 10231, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_259 :
    ltS29_boxOk 6 ⟨10231, 10239, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_260 :
    ltS29_boxOk 6 ⟨10239, 10247, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_261 :
    ltS29_boxOk 6 ⟨10247, 10255, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_262 :
    ltS29_boxOk 6 ⟨10255, 10263, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_263 :
    ltS29_boxOk 6 ⟨10263, 10271, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_264 :
    ltS29_boxOk 6 ⟨10271, 10279, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_265 :
    ltS29_boxOk 6 ⟨10279, 10287, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_266 :
    ltS29_boxOk 6 ⟨10287, 10295, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_267 :
    ltS29_boxOk 6 ⟨10295, 10303, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_268 :
    ltS29_boxOk 6 ⟨10303, 10311, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_269 :
    ltS29_boxOk 6 ⟨10311, 10319, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_270 :
    ltS29_boxOk 6 ⟨10319, 10327, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_271 :
    ltS29_boxOk 6 ⟨10327, 10335, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_272 :
    ltS29_boxOk 6 ⟨10335, 10351, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_273 :
    ltS29_boxOk 6 ⟨10351, 10367, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_274 :
    ltS29_boxOk 6 ⟨10367, 10383, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_275 :
    ltS29_boxOk 6 ⟨10383, 10399, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_276 :
    ltS29_boxOk 6 ⟨10399, 10415, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_277 :
    ltS29_boxOk 6 ⟨10415, 10431, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_278 :
    ltS29_boxOk 6 ⟨10431, 10447, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_279 :
    ltS29_boxOk 6 ⟨10447, 10463, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_280 :
    ltS29_boxOk 6 ⟨10463, 10479, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_281 :
    ltS29_boxOk 6 ⟨10479, 10495, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_282 :
    ltS29_boxOk 6 ⟨10495, 10511, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_283 :
    ltS29_boxOk 6 ⟨10511, 10527, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_284 :
    ltS29_boxOk 6 ⟨10527, 10543, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_285 :
    ltS29_boxOk 6 ⟨10543, 10559, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_286 :
    ltS29_boxOk 6 ⟨10559, 10575, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_287 :
    ltS29_boxOk 6 ⟨10575, 10591, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_288 :
    ltS29_boxOk 6 ⟨10591, 10607, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_289 :
    ltS29_boxOk 6 ⟨10607, 10623, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_290 :
    ltS29_boxOk 6 ⟨10623, 10639, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_291 :
    ltS29_boxOk 6 ⟨10639, 10655, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_292 :
    ltS29_boxOk 6 ⟨10655, 10671, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_293 :
    ltS29_boxOk 6 ⟨10671, 10687, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_294 :
    ltS29_boxOk 6 ⟨10687, 10703, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_295 :
    ltS29_boxOk 6 ⟨10703, 10719, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_296 :
    ltS29_boxOk 6 ⟨10719, 10735, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_297 :
    ltS29_boxOk 6 ⟨10735, 10751, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_298 :
    ltS29_boxOk 6 ⟨10751, 10767, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_299 :
    ltS29_boxOk 6 ⟨10767, 10783, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_300 :
    ltS29_boxOk 6 ⟨10783, 10799, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_301 :
    ltS29_boxOk 6 ⟨10799, 10815, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_302 :
    ltS29_boxOk 6 ⟨10815, 10831, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_303 :
    ltS29_boxOk 6 ⟨10831, 10847, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_304 :
    ltS29_boxOk 6 ⟨10847, 10863, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_305 :
    ltS29_boxOk 6 ⟨10863, 10879, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_306 :
    ltS29_boxOk 6 ⟨10879, 10911, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_307 :
    ltS29_boxOk 6 ⟨10911, 10943, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_308 :
    ltS29_boxOk 6 ⟨10943, 10975, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_309 :
    ltS29_boxOk 6 ⟨10975, 11007, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_310 :
    ltS29_boxOk 6 ⟨11007, 11039, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_311 :
    ltS29_boxOk 6 ⟨11039, 11071, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_312 :
    ltS29_boxOk 6 ⟨11071, 11103, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_313 :
    ltS29_boxOk 6 ⟨11103, 11135, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_314 :
    ltS29_boxOk 6 ⟨11135, 11167, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_315 :
    ltS29_boxOk 6 ⟨11167, 11199, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_316 :
    ltS29_boxOk 6 ⟨11199, 11231, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_317 :
    ltS29_boxOk 6 ⟨11231, 11263, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_318 :
    ltS29_boxOk 6 ⟨11263, 11295, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_319 :
    ltS29_boxOk 6 ⟨11295, 11327, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_320 :
    ltS29_boxOk 6 ⟨11327, 11359, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_321 :
    ltS29_boxOk 6 ⟨11359, 11391, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_322 :
    ltS29_boxOk 6 ⟨11391, 11423, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_323 :
    ltS29_boxOk 6 ⟨11423, 11455, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_324 :
    ltS29_boxOk 6 ⟨11455, 11487, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_325 :
    ltS29_boxOk 6 ⟨11487, 11519, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_326 :
    ltS29_boxOk 6 ⟨11519, 11551, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_327 :
    ltS29_boxOk 6 ⟨11551, 11583, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_328 :
    ltS29_boxOk 6 ⟨11583, 11615, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_329 :
    ltS29_boxOk 6 ⟨11615, 11647, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_330 :
    ltS29_boxOk 6 ⟨11647, 11679, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_331 :
    ltS29_boxOk 6 ⟨11679, 11711, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_332 :
    ltS29_boxOk 6 ⟨11711, 11743, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_333 :
    ltS29_boxOk 6 ⟨11743, 11775, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_334 :
    ltS29_boxOk 6 ⟨11775, 11807, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_335 :
    ltS29_boxOk 6 ⟨11807, 11839, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_336 :
    ltS29_boxOk 6 ⟨11839, 11871, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_337 :
    ltS29_boxOk 6 ⟨11871, 11903, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_338 :
    ltS29_boxOk 6 ⟨11903, 11935, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_339 :
    ltS29_boxOk 6 ⟨11935, 11967, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_340 :
    ltS29_boxOk 6 ⟨11967, 11999, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_341 :
    ltS29_boxOk 6 ⟨11999, 12031, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_342 :
    ltS29_boxOk 6 ⟨12031, 12063, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_343 :
    ltS29_boxOk 6 ⟨12063, 12095, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_344 :
    ltS29_boxOk 6 ⟨12095, 12127, 1024, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_345 :
    ltS29_boxOk 6 ⟨12127, 12191, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_346 :
    ltS29_boxOk 6 ⟨12191, 12255, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_347 :
    ltS29_boxOk 6 ⟨12255, 12319, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_348 :
    ltS29_boxOk 6 ⟨12319, 12383, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_349 :
    ltS29_boxOk 6 ⟨12383, 12447, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_350 :
    ltS29_boxOk 6 ⟨12447, 12511, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_351 :
    ltS29_boxOk 6 ⟨12511, 12575, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_352 :
    ltS29_boxOk 6 ⟨12575, 12639, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_353 :
    ltS29_boxOk 6 ⟨12639, 12703, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_354 :
    ltS29_boxOk 6 ⟨12703, 12767, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_355 :
    ltS29_boxOk 6 ⟨12767, 12831, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_356 :
    ltS29_boxOk 6 ⟨12831, 12895, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_357 :
    ltS29_boxOk 6 ⟨12895, 12959, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_358 :
    ltS29_boxOk 6 ⟨12959, 13023, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_359 :
    ltS29_boxOk 6 ⟨13023, 13087, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_360 :
    ltS29_boxOk 6 ⟨13087, 13151, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_361 :
    ltS29_boxOk 6 ⟨13151, 13215, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_362 :
    ltS29_boxOk 6 ⟨13215, 13279, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_363 :
    ltS29_boxOk 6 ⟨13279, 13343, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_364 :
    ltS29_boxOk 6 ⟨13343, 13407, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_365 :
    ltS29_boxOk 6 ⟨13407, 13471, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_366 :
    ltS29_boxOk 6 ⟨13471, 13535, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_367 :
    ltS29_boxOk 6 ⟨13535, 13599, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_368 :
    ltS29_boxOk 6 ⟨13599, 13663, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_369 :
    ltS29_boxOk 6 ⟨13663, 13727, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_370 :
    ltS29_boxOk 6 ⟨13727, 13791, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_371 :
    ltS29_boxOk 6 ⟨13791, 13855, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_372 :
    ltS29_boxOk 6 ⟨13855, 13919, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_373 :
    ltS29_boxOk 6 ⟨13919, 13983, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_374 :
    ltS29_boxOk 6 ⟨13983, 14047, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_375 :
    ltS29_boxOk 6 ⟨14047, 14111, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_376 :
    ltS29_boxOk 6 ⟨14111, 14175, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_377 :
    ltS29_boxOk 6 ⟨14175, 14239, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_378 :
    ltS29_boxOk 6 ⟨14239, 14303, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_379 :
    ltS29_boxOk 6 ⟨14303, 14431, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_380 :
    ltS29_boxOk 6 ⟨14431, 14559, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_381 :
    ltS29_boxOk 6 ⟨14559, 14687, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_382 :
    ltS29_boxOk 6 ⟨14687, 14815, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_383 :
    ltS29_boxOk 6 ⟨14815, 14943, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_384 :
    ltS29_boxOk 6 ⟨14943, 15071, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_385 :
    ltS29_boxOk 6 ⟨15071, 15199, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_386 :
    ltS29_boxOk 6 ⟨15199, 15327, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_387 :
    ltS29_boxOk 6 ⟨15327, 15455, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_388 :
    ltS29_boxOk 6 ⟨15455, 15583, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_389 :
    ltS29_boxOk 6 ⟨15583, 15711, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_390 :
    ltS29_boxOk 6 ⟨15711, 15839, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_391 :
    ltS29_boxOk 6 ⟨15839, 15967, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_392 :
    ltS29_boxOk 6 ⟨15967, 16095, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_393 :
    ltS29_boxOk 6 ⟨16095, 16223, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_394 :
    ltS29_boxOk 6 ⟨16223, 16351, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_395 :
    ltS29_boxOk 6 ⟨16351, 16479, 1024, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_396 :
    ltS29_boxOk 6 ⟨16479, 16607, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_397 :
    ltS29_boxOk 6 ⟨16607, 16735, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_398 :
    ltS29_boxOk 6 ⟨16735, 16863, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_399 :
    ltS29_boxOk 6 ⟨16863, 16991, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_400 :
    ltS29_boxOk 6 ⟨16991, 17119, 1024, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_401 :
    ltS29_boxOk 6 ⟨17119, 17247, 1024, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_402 :
    ltS29_boxOk 6 ⟨17247, 17375, 1024, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_403 :
    ltS29_boxOk 6 ⟨17375, 17503, 1024, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_404 :
    ltS29_boxOk 6 ⟨17503, 17631, 1024, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_405 :
    ltS29_boxOk 6 ⟨17631, 17759, 1024, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_406 :
    ltS29_boxOk 6 ⟨17759, 18015, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_407 :
    ltS29_boxOk 6 ⟨18015, 18271, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_408 :
    ltS29_boxOk 6 ⟨18271, 18527, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_409 :
    ltS29_boxOk 6 ⟨18527, 18783, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_410 :
    ltS29_boxOk 6 ⟨18783, 19039, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_411 :
    ltS29_boxOk 6 ⟨19039, 19295, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_412 :
    ltS29_boxOk 6 ⟨19295, 19551, 1024, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_413 :
    ltS29_boxOk 6 ⟨19551, 19807, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_414 :
    ltS29_boxOk 6 ⟨19807, 20063, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_415 :
    ltS29_boxOk 6 ⟨20063, 20319, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_416 :
    ltS29_boxOk 6 ⟨20319, 20575, 1024, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_417 :
    ltS29_boxOk 6 ⟨20575, 20831, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_418 :
    ltS29_boxOk 6 ⟨20831, 21087, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_419 :
    ltS29_boxOk 6 ⟨21087, 21343, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_420 :
    ltS29_boxOk 6 ⟨21343, 21599, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_421 :
    ltS29_boxOk 6 ⟨21599, 21855, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_422 :
    ltS29_boxOk 6 ⟨21855, 22111, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_423 :
    ltS29_boxOk 6 ⟨22111, 22367, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_424 :
    ltS29_boxOk 6 ⟨22367, 22623, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_425 :
    ltS29_boxOk 6 ⟨22623, 22879, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_426 :
    ltS29_boxOk 6 ⟨22879, 23135, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_427 :
    ltS29_boxOk 6 ⟨23135, 23391, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_428 :
    ltS29_boxOk 6 ⟨23391, 23647, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_429 :
    ltS29_boxOk 6 ⟨23647, 24159, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_430 :
    ltS29_boxOk 6 ⟨24159, 24671, 1024, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_431 :
    ltS29_boxOk 6 ⟨24671, 25183, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_432 :
    ltS29_boxOk 6 ⟨25183, 25695, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_433 :
    ltS29_boxOk 6 ⟨25695, 26207, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_434 :
    ltS29_boxOk 6 ⟨26207, 26719, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_435 :
    ltS29_boxOk 6 ⟨26719, 27231, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_436 :
    ltS29_boxOk 6 ⟨27231, 27743, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_437 :
    ltS29_boxOk 6 ⟨27743, 28255, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_438 :
    ltS29_boxOk 6 ⟨28255, 28767, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_439 :
    ltS29_boxOk 6 ⟨28767, 29279, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_440 :
    ltS29_boxOk 6 ⟨29279, 29791, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_441 :
    ltS29_boxOk 6 ⟨29791, 30303, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_442 :
    ltS29_boxOk 6 ⟨30303, 30815, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_443 :
    ltS29_boxOk 6 ⟨30815, 31327, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_444 :
    ltS29_boxOk 6 ⟨31327, 31839, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_445 :
    ltS29_boxOk 6 ⟨31839, 32351, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_446 :
    ltS29_boxOk 6 ⟨32351, 32863, 1024, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_447 :
    ltS29_boxOk 6 ⟨32863, 33375, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_448 :
    ltS29_boxOk 6 ⟨33375, 33887, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_449 :
    ltS29_boxOk 6 ⟨33887, 34399, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_450 :
    ltS29_boxOk 6 ⟨34399, 35423, 1024, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_451 :
    ltS29_boxOk 6 ⟨35423, 36447, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_452 :
    ltS29_boxOk 6 ⟨36447, 37471, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_453 :
    ltS29_boxOk 6 ⟨37471, 38495, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_454 :
    ltS29_boxOk 6 ⟨38495, 39519, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_455 :
    ltS29_boxOk 6 ⟨39519, 40543, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_456 :
    ltS29_boxOk 6 ⟨40543, 41567, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_457 :
    ltS29_boxOk 6 ⟨41567, 42591, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_458 :
    ltS29_boxOk 6 ⟨42591, 43615, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_459 :
    ltS29_boxOk 6 ⟨43615, 44639, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_460 :
    ltS29_boxOk 6 ⟨44639, 45663, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_461 :
    ltS29_boxOk 6 ⟨45663, 46687, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_462 :
    ltS29_boxOk 6 ⟨46687, 47711, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_463 :
    ltS29_boxOk 6 ⟨47711, 48735, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_464 :
    ltS29_boxOk 6 ⟨48735, 49759, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_465 :
    ltS29_boxOk 6 ⟨49759, 50783, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_466 :
    ltS29_boxOk 6 ⟨50783, 51807, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_467 :
    ltS29_boxOk 6 ⟨51807, 52831, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_468 :
    ltS29_boxOk 6 ⟨52831, 53855, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_469 :
    ltS29_boxOk 6 ⟨53855, 54879, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_470 :
    ltS29_boxOk 6 ⟨54879, 55903, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_471 :
    ltS29_boxOk 6 ⟨55903, 57951, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_472 :
    ltS29_boxOk 6 ⟨115902, 119391, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_473 :
    ltS29_boxOk 6 ⟨119391, 122880, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      7625 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      7 1 (ltS29_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_59 <|
  hr
private theorem ltS29_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      9129 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      7625 1024 (ltS29_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_119 <|
  hr
private theorem ltS29_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      9881 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      9129 1024 (ltS29_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_179 <|
  hr
private theorem ltS29_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      10103 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      9881 1024 (ltS29_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_239 <|
  hr
private theorem ltS29_sp6_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      10783 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      10103 1024 (ltS29_sp6_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_299 <|
  hr
private theorem ltS29_sp6_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      13087 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      10783 1024 (ltS29_sp6_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_359 <|
  hr
private theorem ltS29_sp6_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      21343 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      13087 1024 (ltS29_sp6_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_419 <|
  hr
private theorem ltS29_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      21343 1024 ltS29_sp6_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp6_473 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS29_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      6 60 1
      7 1 ltS29_sp6_boxes = true :=
  ltS29_sp6_ok_s0 <|
  ltS29_sp6_ok_s1 <|
  ltS29_sp6_ok_s2 <|
  ltS29_sp6_ok_s3 <|
  ltS29_sp6_ok_s4 <|
  ltS29_sp6_ok_s5 <|
  ltS29_sp6_ok_s6 <|
  ltS29_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
