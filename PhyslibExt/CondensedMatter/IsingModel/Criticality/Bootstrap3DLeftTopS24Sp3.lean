/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS24Core

/-!
# Single Spin Chunk 3 for `[0.5048, 0.5051] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS24` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS24_sp8_0 :
    ltS24_boxOk 8 ⟨4608, 4609, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_1 :
    ltS24_boxOk 8 ⟨9218, 9219, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_2 :
    ltS24_boxOk 8 ⟨9219, 9220, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_3 :
    ltS24_boxOk 8 ⟨9220, 9221, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_4 :
    ltS24_boxOk 8 ⟨9221, 9222, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_5 :
    ltS24_boxOk 8 ⟨9222, 9223, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_6 :
    ltS24_boxOk 8 ⟨9223, 9224, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_7 :
    ltS24_boxOk 8 ⟨9224, 9225, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_8 :
    ltS24_boxOk 8 ⟨9225, 9227, 1024, 26, 9, 2⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_9 :
    ltS24_boxOk 8 ⟨9227, 9229, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_10 :
    ltS24_boxOk 8 ⟨9229, 9231, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_11 :
    ltS24_boxOk 8 ⟨9231, 9233, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_12 :
    ltS24_boxOk 8 ⟨9233, 9235, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_13 :
    ltS24_boxOk 8 ⟨9235, 9237, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_14 :
    ltS24_boxOk 8 ⟨9237, 9239, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_15 :
    ltS24_boxOk 8 ⟨9239, 9241, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_16 :
    ltS24_boxOk 8 ⟨9241, 9243, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_17 :
    ltS24_boxOk 8 ⟨9243, 9245, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_18 :
    ltS24_boxOk 8 ⟨9245, 9249, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_19 :
    ltS24_boxOk 8 ⟨9249, 9253, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_20 :
    ltS24_boxOk 8 ⟨9253, 9257, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_21 :
    ltS24_boxOk 8 ⟨9257, 9261, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_22 :
    ltS24_boxOk 8 ⟨9261, 9265, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_23 :
    ltS24_boxOk 8 ⟨9265, 9269, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_24 :
    ltS24_boxOk 8 ⟨9269, 9273, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_25 :
    ltS24_boxOk 8 ⟨9273, 9277, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_26 :
    ltS24_boxOk 8 ⟨9277, 9281, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_27 :
    ltS24_boxOk 8 ⟨9281, 9285, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_28 :
    ltS24_boxOk 8 ⟨9285, 9289, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_29 :
    ltS24_boxOk 8 ⟨9289, 9293, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_30 :
    ltS24_boxOk 8 ⟨9293, 9297, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_31 :
    ltS24_boxOk 8 ⟨9297, 9305, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_32 :
    ltS24_boxOk 8 ⟨9305, 9313, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_33 :
    ltS24_boxOk 8 ⟨9313, 9321, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_34 :
    ltS24_boxOk 8 ⟨9321, 9329, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_35 :
    ltS24_boxOk 8 ⟨9329, 9337, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_36 :
    ltS24_boxOk 8 ⟨9337, 9345, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_37 :
    ltS24_boxOk 8 ⟨9345, 9353, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_38 :
    ltS24_boxOk 8 ⟨9353, 9361, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_39 :
    ltS24_boxOk 8 ⟨9361, 9369, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_40 :
    ltS24_boxOk 8 ⟨9369, 9377, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_41 :
    ltS24_boxOk 8 ⟨9377, 9385, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_42 :
    ltS24_boxOk 8 ⟨9385, 9393, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_43 :
    ltS24_boxOk 8 ⟨9393, 9401, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_44 :
    ltS24_boxOk 8 ⟨9401, 9409, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_45 :
    ltS24_boxOk 8 ⟨9409, 9417, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_46 :
    ltS24_boxOk 8 ⟨9417, 9425, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_47 :
    ltS24_boxOk 8 ⟨9425, 9433, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_48 :
    ltS24_boxOk 8 ⟨9433, 9441, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_49 :
    ltS24_boxOk 8 ⟨9441, 9449, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_50 :
    ltS24_boxOk 8 ⟨9449, 9457, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_51 :
    ltS24_boxOk 8 ⟨9457, 9473, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_52 :
    ltS24_boxOk 8 ⟨9473, 9489, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_53 :
    ltS24_boxOk 8 ⟨9489, 9505, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_54 :
    ltS24_boxOk 8 ⟨9505, 9521, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_55 :
    ltS24_boxOk 8 ⟨9521, 9537, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_56 :
    ltS24_boxOk 8 ⟨9537, 9553, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_57 :
    ltS24_boxOk 8 ⟨9553, 9569, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_58 :
    ltS24_boxOk 8 ⟨9569, 9585, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_59 :
    ltS24_boxOk 8 ⟨9585, 9601, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_60 :
    ltS24_boxOk 8 ⟨9601, 9617, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_61 :
    ltS24_boxOk 8 ⟨9617, 9633, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_62 :
    ltS24_boxOk 8 ⟨9633, 9649, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_63 :
    ltS24_boxOk 8 ⟨9649, 9665, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_64 :
    ltS24_boxOk 8 ⟨9665, 9681, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_65 :
    ltS24_boxOk 8 ⟨9681, 9697, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_66 :
    ltS24_boxOk 8 ⟨9697, 9713, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_67 :
    ltS24_boxOk 8 ⟨9713, 9729, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_68 :
    ltS24_boxOk 8 ⟨9729, 9745, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_69 :
    ltS24_boxOk 8 ⟨9745, 9761, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_70 :
    ltS24_boxOk 8 ⟨9761, 9777, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_71 :
    ltS24_boxOk 8 ⟨9777, 9793, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_72 :
    ltS24_boxOk 8 ⟨9793, 9809, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_73 :
    ltS24_boxOk 8 ⟨9809, 9825, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_74 :
    ltS24_boxOk 8 ⟨9825, 9841, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_75 :
    ltS24_boxOk 8 ⟨9841, 9857, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_76 :
    ltS24_boxOk 8 ⟨9857, 9873, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_77 :
    ltS24_boxOk 8 ⟨9873, 9889, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_78 :
    ltS24_boxOk 8 ⟨9889, 9905, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_79 :
    ltS24_boxOk 8 ⟨9905, 9921, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_80 :
    ltS24_boxOk 8 ⟨9921, 9937, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_81 :
    ltS24_boxOk 8 ⟨9937, 9953, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_82 :
    ltS24_boxOk 8 ⟨9953, 9969, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_83 :
    ltS24_boxOk 8 ⟨9969, 9985, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_84 :
    ltS24_boxOk 8 ⟨9985, 10001, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_85 :
    ltS24_boxOk 8 ⟨10001, 10017, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_86 :
    ltS24_boxOk 8 ⟨10017, 10033, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_87 :
    ltS24_boxOk 8 ⟨10033, 10049, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_88 :
    ltS24_boxOk 8 ⟨10049, 10065, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_89 :
    ltS24_boxOk 8 ⟨10065, 10081, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_90 :
    ltS24_boxOk 8 ⟨10081, 10097, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_91 :
    ltS24_boxOk 8 ⟨10097, 10113, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_92 :
    ltS24_boxOk 8 ⟨10113, 10129, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_93 :
    ltS24_boxOk 8 ⟨10129, 10145, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_94 :
    ltS24_boxOk 8 ⟨10145, 10161, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_95 :
    ltS24_boxOk 8 ⟨10161, 10177, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_96 :
    ltS24_boxOk 8 ⟨10177, 10193, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_97 :
    ltS24_boxOk 8 ⟨10193, 10209, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_98 :
    ltS24_boxOk 8 ⟨10209, 10225, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_99 :
    ltS24_boxOk 8 ⟨10225, 10241, 1024, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_100 :
    ltS24_boxOk 8 ⟨10241, 10257, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_101 :
    ltS24_boxOk 8 ⟨10257, 10273, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_102 :
    ltS24_boxOk 8 ⟨10273, 10289, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_103 :
    ltS24_boxOk 8 ⟨10289, 10305, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_104 :
    ltS24_boxOk 8 ⟨10305, 10321, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_105 :
    ltS24_boxOk 8 ⟨10321, 10337, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_106 :
    ltS24_boxOk 8 ⟨10337, 10353, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_107 :
    ltS24_boxOk 8 ⟨10353, 10369, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_108 :
    ltS24_boxOk 8 ⟨10369, 10385, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_109 :
    ltS24_boxOk 8 ⟨10385, 10401, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_110 :
    ltS24_boxOk 8 ⟨10401, 10417, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_111 :
    ltS24_boxOk 8 ⟨10417, 10433, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_112 :
    ltS24_boxOk 8 ⟨10433, 10449, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_113 :
    ltS24_boxOk 8 ⟨10449, 10465, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_114 :
    ltS24_boxOk 8 ⟨10465, 10481, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_115 :
    ltS24_boxOk 8 ⟨10481, 10497, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_116 :
    ltS24_boxOk 8 ⟨10497, 10513, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_117 :
    ltS24_boxOk 8 ⟨10513, 10529, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_118 :
    ltS24_boxOk 8 ⟨10529, 10545, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_119 :
    ltS24_boxOk 8 ⟨10545, 10561, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_120 :
    ltS24_boxOk 8 ⟨10561, 10577, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_121 :
    ltS24_boxOk 8 ⟨10577, 10593, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_122 :
    ltS24_boxOk 8 ⟨10593, 10609, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_123 :
    ltS24_boxOk 8 ⟨10609, 10625, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_124 :
    ltS24_boxOk 8 ⟨10625, 10641, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_125 :
    ltS24_boxOk 8 ⟨10641, 10657, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_126 :
    ltS24_boxOk 8 ⟨10657, 10673, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_127 :
    ltS24_boxOk 8 ⟨10673, 10689, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_128 :
    ltS24_boxOk 8 ⟨10689, 10705, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_129 :
    ltS24_boxOk 8 ⟨10705, 10721, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_130 :
    ltS24_boxOk 8 ⟨10721, 10737, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_131 :
    ltS24_boxOk 8 ⟨10737, 10753, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_132 :
    ltS24_boxOk 8 ⟨10753, 10769, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_133 :
    ltS24_boxOk 8 ⟨10769, 10785, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_134 :
    ltS24_boxOk 8 ⟨10785, 10801, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_135 :
    ltS24_boxOk 8 ⟨10801, 10817, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_136 :
    ltS24_boxOk 8 ⟨10817, 10833, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_137 :
    ltS24_boxOk 8 ⟨10833, 10849, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_138 :
    ltS24_boxOk 8 ⟨10849, 10865, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_139 :
    ltS24_boxOk 8 ⟨10865, 10881, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_140 :
    ltS24_boxOk 8 ⟨10881, 10897, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_141 :
    ltS24_boxOk 8 ⟨10897, 10905, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_142 :
    ltS24_boxOk 8 ⟨10905, 10913, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_143 :
    ltS24_boxOk 8 ⟨10913, 10921, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_144 :
    ltS24_boxOk 8 ⟨10921, 10929, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_145 :
    ltS24_boxOk 8 ⟨10929, 10937, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_146 :
    ltS24_boxOk 8 ⟨10937, 10945, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_147 :
    ltS24_boxOk 8 ⟨10945, 10953, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_148 :
    ltS24_boxOk 8 ⟨10953, 10961, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_149 :
    ltS24_boxOk 8 ⟨10961, 10969, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_150 :
    ltS24_boxOk 8 ⟨10969, 10977, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_151 :
    ltS24_boxOk 8 ⟨10977, 10985, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_152 :
    ltS24_boxOk 8 ⟨10985, 10993, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_153 :
    ltS24_boxOk 8 ⟨10993, 11001, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_154 :
    ltS24_boxOk 8 ⟨11001, 11009, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_155 :
    ltS24_boxOk 8 ⟨11009, 11017, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_156 :
    ltS24_boxOk 8 ⟨11017, 11025, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_157 :
    ltS24_boxOk 8 ⟨11025, 11033, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_158 :
    ltS24_boxOk 8 ⟨11033, 11041, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_159 :
    ltS24_boxOk 8 ⟨11041, 11049, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_160 :
    ltS24_boxOk 8 ⟨11049, 11057, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_161 :
    ltS24_boxOk 8 ⟨11057, 11065, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_162 :
    ltS24_boxOk 8 ⟨11065, 11073, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_163 :
    ltS24_boxOk 8 ⟨11073, 11081, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_164 :
    ltS24_boxOk 8 ⟨11081, 11089, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_165 :
    ltS24_boxOk 8 ⟨11089, 11097, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_166 :
    ltS24_boxOk 8 ⟨11097, 11105, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_167 :
    ltS24_boxOk 8 ⟨11105, 11113, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_168 :
    ltS24_boxOk 8 ⟨11113, 11121, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_169 :
    ltS24_boxOk 8 ⟨11121, 11129, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_170 :
    ltS24_boxOk 8 ⟨11129, 11137, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_171 :
    ltS24_boxOk 8 ⟨11137, 11145, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_172 :
    ltS24_boxOk 8 ⟨11145, 11153, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_173 :
    ltS24_boxOk 8 ⟨11153, 11161, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_174 :
    ltS24_boxOk 8 ⟨11161, 11169, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_175 :
    ltS24_boxOk 8 ⟨11169, 11177, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_176 :
    ltS24_boxOk 8 ⟨11177, 11185, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_177 :
    ltS24_boxOk 8 ⟨11185, 11189, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_178 :
    ltS24_boxOk 8 ⟨11189, 11193, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_179 :
    ltS24_boxOk 8 ⟨11193, 11197, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_180 :
    ltS24_boxOk 8 ⟨11197, 11201, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_181 :
    ltS24_boxOk 8 ⟨11201, 11205, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_182 :
    ltS24_boxOk 8 ⟨11205, 11209, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_183 :
    ltS24_boxOk 8 ⟨11209, 11213, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_184 :
    ltS24_boxOk 8 ⟨11213, 11217, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_185 :
    ltS24_boxOk 8 ⟨11217, 11221, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_186 :
    ltS24_boxOk 8 ⟨11221, 11225, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_187 :
    ltS24_boxOk 8 ⟨11225, 11229, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_188 :
    ltS24_boxOk 8 ⟨11229, 11233, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_189 :
    ltS24_boxOk 8 ⟨11233, 11237, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_190 :
    ltS24_boxOk 8 ⟨11237, 11241, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_191 :
    ltS24_boxOk 8 ⟨11241, 11245, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_192 :
    ltS24_boxOk 8 ⟨11245, 11249, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_193 :
    ltS24_boxOk 8 ⟨11249, 11253, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_194 :
    ltS24_boxOk 8 ⟨11253, 11257, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_195 :
    ltS24_boxOk 8 ⟨11257, 11261, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_196 :
    ltS24_boxOk 8 ⟨11261, 11269, 1024, 25, 9, 2⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_197 :
    ltS24_boxOk 8 ⟨11269, 11277, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_198 :
    ltS24_boxOk 8 ⟨11277, 11285, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_199 :
    ltS24_boxOk 8 ⟨11285, 11293, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_200 :
    ltS24_boxOk 8 ⟨11293, 11301, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_201 :
    ltS24_boxOk 8 ⟨11301, 11309, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_202 :
    ltS24_boxOk 8 ⟨11309, 11317, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_203 :
    ltS24_boxOk 8 ⟨11317, 11325, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_204 :
    ltS24_boxOk 8 ⟨11325, 11333, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_205 :
    ltS24_boxOk 8 ⟨11333, 11341, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_206 :
    ltS24_boxOk 8 ⟨11341, 11349, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_207 :
    ltS24_boxOk 8 ⟨11349, 11357, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_208 :
    ltS24_boxOk 8 ⟨11357, 11365, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_209 :
    ltS24_boxOk 8 ⟨11365, 11373, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_210 :
    ltS24_boxOk 8 ⟨11373, 11381, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_211 :
    ltS24_boxOk 8 ⟨11381, 11389, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_212 :
    ltS24_boxOk 8 ⟨11389, 11397, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_213 :
    ltS24_boxOk 8 ⟨11397, 11405, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_214 :
    ltS24_boxOk 8 ⟨11405, 11413, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_215 :
    ltS24_boxOk 8 ⟨11413, 11421, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_216 :
    ltS24_boxOk 8 ⟨11421, 11429, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_217 :
    ltS24_boxOk 8 ⟨11429, 11437, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_218 :
    ltS24_boxOk 8 ⟨11437, 11445, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_219 :
    ltS24_boxOk 8 ⟨11445, 11453, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_220 :
    ltS24_boxOk 8 ⟨11453, 11461, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_221 :
    ltS24_boxOk 8 ⟨11461, 11469, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_222 :
    ltS24_boxOk 8 ⟨11469, 11477, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_223 :
    ltS24_boxOk 8 ⟨11477, 11485, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_224 :
    ltS24_boxOk 8 ⟨11485, 11493, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_225 :
    ltS24_boxOk 8 ⟨11493, 11501, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_226 :
    ltS24_boxOk 8 ⟨11501, 11517, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_227 :
    ltS24_boxOk 8 ⟨11517, 11533, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_228 :
    ltS24_boxOk 8 ⟨11533, 11549, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_229 :
    ltS24_boxOk 8 ⟨11549, 11565, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_230 :
    ltS24_boxOk 8 ⟨11565, 11581, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_231 :
    ltS24_boxOk 8 ⟨11581, 11597, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_232 :
    ltS24_boxOk 8 ⟨11597, 11613, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_233 :
    ltS24_boxOk 8 ⟨11613, 11629, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_234 :
    ltS24_boxOk 8 ⟨11629, 11645, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_235 :
    ltS24_boxOk 8 ⟨11645, 11661, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_236 :
    ltS24_boxOk 8 ⟨11661, 11677, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_237 :
    ltS24_boxOk 8 ⟨11677, 11693, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_238 :
    ltS24_boxOk 8 ⟨11693, 11709, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_239 :
    ltS24_boxOk 8 ⟨11709, 11725, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_240 :
    ltS24_boxOk 8 ⟨11725, 11741, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_241 :
    ltS24_boxOk 8 ⟨11741, 11757, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_242 :
    ltS24_boxOk 8 ⟨11757, 11773, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_243 :
    ltS24_boxOk 8 ⟨11773, 11789, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_244 :
    ltS24_boxOk 8 ⟨11789, 11805, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_245 :
    ltS24_boxOk 8 ⟨11805, 11821, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_246 :
    ltS24_boxOk 8 ⟨11821, 11837, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_247 :
    ltS24_boxOk 8 ⟨11837, 11853, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_248 :
    ltS24_boxOk 8 ⟨11853, 11869, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_249 :
    ltS24_boxOk 8 ⟨11869, 11885, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_250 :
    ltS24_boxOk 8 ⟨11885, 11901, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_251 :
    ltS24_boxOk 8 ⟨11901, 11917, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_252 :
    ltS24_boxOk 8 ⟨11917, 11933, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_253 :
    ltS24_boxOk 8 ⟨11933, 11949, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_254 :
    ltS24_boxOk 8 ⟨11949, 11965, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_255 :
    ltS24_boxOk 8 ⟨11965, 11997, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_256 :
    ltS24_boxOk 8 ⟨11997, 12029, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_257 :
    ltS24_boxOk 8 ⟨12029, 12061, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_258 :
    ltS24_boxOk 8 ⟨12061, 12093, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_259 :
    ltS24_boxOk 8 ⟨12093, 12125, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_260 :
    ltS24_boxOk 8 ⟨12125, 12157, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_261 :
    ltS24_boxOk 8 ⟨12157, 12189, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_262 :
    ltS24_boxOk 8 ⟨12189, 12221, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_263 :
    ltS24_boxOk 8 ⟨12221, 12253, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_264 :
    ltS24_boxOk 8 ⟨12253, 12285, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_265 :
    ltS24_boxOk 8 ⟨12285, 12317, 1024, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_266 :
    ltS24_boxOk 8 ⟨12317, 12349, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_267 :
    ltS24_boxOk 8 ⟨12349, 12381, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_268 :
    ltS24_boxOk 8 ⟨12381, 12413, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_269 :
    ltS24_boxOk 8 ⟨12413, 12445, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_270 :
    ltS24_boxOk 8 ⟨12445, 12477, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_271 :
    ltS24_boxOk 8 ⟨12477, 12509, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_272 :
    ltS24_boxOk 8 ⟨12509, 12541, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_273 :
    ltS24_boxOk 8 ⟨12541, 12573, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_274 :
    ltS24_boxOk 8 ⟨12573, 12605, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_275 :
    ltS24_boxOk 8 ⟨12605, 12637, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_276 :
    ltS24_boxOk 8 ⟨12637, 12669, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_277 :
    ltS24_boxOk 8 ⟨12669, 12701, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_278 :
    ltS24_boxOk 8 ⟨12701, 12733, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_279 :
    ltS24_boxOk 8 ⟨12733, 12765, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_280 :
    ltS24_boxOk 8 ⟨12765, 12797, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_281 :
    ltS24_boxOk 8 ⟨12797, 12829, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_282 :
    ltS24_boxOk 8 ⟨12829, 12861, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_283 :
    ltS24_boxOk 8 ⟨12861, 12893, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_284 :
    ltS24_boxOk 8 ⟨12893, 12925, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_285 :
    ltS24_boxOk 8 ⟨12925, 12957, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_286 :
    ltS24_boxOk 8 ⟨12957, 12989, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_287 :
    ltS24_boxOk 8 ⟨12989, 13021, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_288 :
    ltS24_boxOk 8 ⟨13021, 13085, 1024, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_289 :
    ltS24_boxOk 8 ⟨13085, 13149, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_290 :
    ltS24_boxOk 8 ⟨13149, 13213, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_291 :
    ltS24_boxOk 8 ⟨13213, 13277, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_292 :
    ltS24_boxOk 8 ⟨13277, 13341, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_293 :
    ltS24_boxOk 8 ⟨13341, 13405, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_294 :
    ltS24_boxOk 8 ⟨13405, 13469, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_295 :
    ltS24_boxOk 8 ⟨13469, 13533, 1024, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_296 :
    ltS24_boxOk 8 ⟨13533, 13597, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_297 :
    ltS24_boxOk 8 ⟨13597, 13661, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_298 :
    ltS24_boxOk 8 ⟨13661, 13725, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_299 :
    ltS24_boxOk 8 ⟨13725, 13789, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_300 :
    ltS24_boxOk 8 ⟨13789, 13853, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_301 :
    ltS24_boxOk 8 ⟨13853, 13917, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_302 :
    ltS24_boxOk 8 ⟨13917, 13981, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_303 :
    ltS24_boxOk 8 ⟨13981, 14045, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_304 :
    ltS24_boxOk 8 ⟨14045, 14109, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_305 :
    ltS24_boxOk 8 ⟨14109, 14173, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_306 :
    ltS24_boxOk 8 ⟨14173, 14237, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_307 :
    ltS24_boxOk 8 ⟨14237, 14301, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_308 :
    ltS24_boxOk 8 ⟨14301, 14365, 1024, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_309 :
    ltS24_boxOk 8 ⟨14365, 14429, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_310 :
    ltS24_boxOk 8 ⟨14429, 14493, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_311 :
    ltS24_boxOk 8 ⟨14493, 14557, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_312 :
    ltS24_boxOk 8 ⟨14557, 14621, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_313 :
    ltS24_boxOk 8 ⟨14621, 14685, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_314 :
    ltS24_boxOk 8 ⟨14685, 14749, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_315 :
    ltS24_boxOk 8 ⟨14749, 14813, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_316 :
    ltS24_boxOk 8 ⟨14813, 14877, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_317 :
    ltS24_boxOk 8 ⟨14877, 14941, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_318 :
    ltS24_boxOk 8 ⟨14941, 15005, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_319 :
    ltS24_boxOk 8 ⟨15005, 15069, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_320 :
    ltS24_boxOk 8 ⟨15069, 15133, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_321 :
    ltS24_boxOk 8 ⟨15133, 15261, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_322 :
    ltS24_boxOk 8 ⟨15261, 15389, 1024, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_323 :
    ltS24_boxOk 8 ⟨15389, 15517, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_324 :
    ltS24_boxOk 8 ⟨15517, 15645, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_325 :
    ltS24_boxOk 8 ⟨15645, 15773, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_326 :
    ltS24_boxOk 8 ⟨15773, 15901, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_327 :
    ltS24_boxOk 8 ⟨15901, 16029, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_328 :
    ltS24_boxOk 8 ⟨16029, 16157, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_329 :
    ltS24_boxOk 8 ⟨16157, 16285, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_330 :
    ltS24_boxOk 8 ⟨16285, 16413, 1024, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_331 :
    ltS24_boxOk 8 ⟨16413, 16541, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_332 :
    ltS24_boxOk 8 ⟨16541, 16669, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_333 :
    ltS24_boxOk 8 ⟨16669, 16797, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_334 :
    ltS24_boxOk 8 ⟨16797, 16925, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_335 :
    ltS24_boxOk 8 ⟨16925, 17053, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_336 :
    ltS24_boxOk 8 ⟨17053, 17181, 1024, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_337 :
    ltS24_boxOk 8 ⟨17181, 17309, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_338 :
    ltS24_boxOk 8 ⟨17309, 17437, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_339 :
    ltS24_boxOk 8 ⟨17437, 17565, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_340 :
    ltS24_boxOk 8 ⟨17565, 17693, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_341 :
    ltS24_boxOk 8 ⟨17693, 17821, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_342 :
    ltS24_boxOk 8 ⟨17821, 17949, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_343 :
    ltS24_boxOk 8 ⟨17949, 18077, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_344 :
    ltS24_boxOk 8 ⟨18077, 18205, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_345 :
    ltS24_boxOk 8 ⟨18205, 18333, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_346 :
    ltS24_boxOk 8 ⟨18333, 18461, 1024, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_347 :
    ltS24_boxOk 8 ⟨18461, 18589, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_348 :
    ltS24_boxOk 8 ⟨18589, 18717, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_349 :
    ltS24_boxOk 8 ⟨18717, 18973, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_350 :
    ltS24_boxOk 8 ⟨18973, 19229, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_351 :
    ltS24_boxOk 8 ⟨19229, 19485, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_352 :
    ltS24_boxOk 8 ⟨19485, 19741, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_353 :
    ltS24_boxOk 8 ⟨19741, 19997, 1024, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_354 :
    ltS24_boxOk 8 ⟨19997, 20253, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_355 :
    ltS24_boxOk 8 ⟨20253, 20509, 1024, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_356 :
    ltS24_boxOk 8 ⟨20509, 20765, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_357 :
    ltS24_boxOk 8 ⟨20765, 21021, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_358 :
    ltS24_boxOk 8 ⟨21021, 21277, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_359 :
    ltS24_boxOk 8 ⟨21277, 21533, 1024, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_360 :
    ltS24_boxOk 8 ⟨21533, 21789, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_361 :
    ltS24_boxOk 8 ⟨21789, 22045, 1024, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_362 :
    ltS24_boxOk 8 ⟨22045, 22301, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_363 :
    ltS24_boxOk 8 ⟨22301, 22557, 1024, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_364 :
    ltS24_boxOk 8 ⟨22557, 22813, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_365 :
    ltS24_boxOk 8 ⟨22813, 23069, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_366 :
    ltS24_boxOk 8 ⟨23069, 23325, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_367 :
    ltS24_boxOk 8 ⟨23325, 23581, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_368 :
    ltS24_boxOk 8 ⟨23581, 23837, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_369 :
    ltS24_boxOk 8 ⟨23837, 24093, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_370 :
    ltS24_boxOk 8 ⟨24093, 24349, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_371 :
    ltS24_boxOk 8 ⟨24349, 24605, 1024, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_372 :
    ltS24_boxOk 8 ⟨24605, 25117, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_373 :
    ltS24_boxOk 8 ⟨25117, 25629, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_374 :
    ltS24_boxOk 8 ⟨25629, 26141, 1024, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_375 :
    ltS24_boxOk 8 ⟨26141, 26653, 1024, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_376 :
    ltS24_boxOk 8 ⟨26653, 27165, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_377 :
    ltS24_boxOk 8 ⟨27165, 27677, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_378 :
    ltS24_boxOk 8 ⟨27677, 28189, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_379 :
    ltS24_boxOk 8 ⟨28189, 28701, 1024, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_380 :
    ltS24_boxOk 8 ⟨28701, 29213, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_381 :
    ltS24_boxOk 8 ⟨29213, 29725, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_382 :
    ltS24_boxOk 8 ⟨29725, 30237, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_383 :
    ltS24_boxOk 8 ⟨30237, 30749, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_384 :
    ltS24_boxOk 8 ⟨30749, 31261, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_385 :
    ltS24_boxOk 8 ⟨31261, 31773, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_386 :
    ltS24_boxOk 8 ⟨31773, 32285, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_387 :
    ltS24_boxOk 8 ⟨32285, 32797, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_388 :
    ltS24_boxOk 8 ⟨32797, 33309, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_389 :
    ltS24_boxOk 8 ⟨33309, 33821, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_390 :
    ltS24_boxOk 8 ⟨33821, 34333, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_391 :
    ltS24_boxOk 8 ⟨34333, 34845, 1024, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_392 :
    ltS24_boxOk 8 ⟨34845, 35357, 1024, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_393 :
    ltS24_boxOk 8 ⟨35357, 36381, 1024, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_394 :
    ltS24_boxOk 8 ⟨36381, 37405, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_395 :
    ltS24_boxOk 8 ⟨37405, 38429, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_396 :
    ltS24_boxOk 8 ⟨38429, 39453, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_397 :
    ltS24_boxOk 8 ⟨39453, 40477, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_398 :
    ltS24_boxOk 8 ⟨40477, 41501, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_399 :
    ltS24_boxOk 8 ⟨41501, 42525, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_400 :
    ltS24_boxOk 8 ⟨42525, 43549, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_401 :
    ltS24_boxOk 8 ⟨43549, 44573, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_402 :
    ltS24_boxOk 8 ⟨44573, 45597, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_403 :
    ltS24_boxOk 8 ⟨45597, 46621, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_404 :
    ltS24_boxOk 8 ⟨46621, 47645, 1024, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_405 :
    ltS24_boxOk 8 ⟨47645, 48669, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_406 :
    ltS24_boxOk 8 ⟨48669, 49693, 1024, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_407 :
    ltS24_boxOk 8 ⟨49693, 50717, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_408 :
    ltS24_boxOk 8 ⟨50717, 51741, 1024, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_409 :
    ltS24_boxOk 8 ⟨51741, 52765, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_410 :
    ltS24_boxOk 8 ⟨52765, 53789, 1024, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_411 :
    ltS24_boxOk 8 ⟨53789, 54813, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_412 :
    ltS24_boxOk 8 ⟨54813, 55837, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_413 :
    ltS24_boxOk 8 ⟨55837, 56861, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_414 :
    ltS24_boxOk 8 ⟨56861, 58909, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_415 :
    ltS24_boxOk 8 ⟨117818, 120349, 2048, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_416 :
    ltS24_boxOk 8 ⟨120349, 122880, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      9601 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      9 1 (ltS24_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_59 <|
  hr
private theorem ltS24_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      10561 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      9601 1024 (ltS24_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_119 <|
  hr
private theorem ltS24_sp8_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      11197 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      10561 1024 (ltS24_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_179 <|
  hr
private theorem ltS24_sp8_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      11725 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      11197 1024 (ltS24_sp8_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_239 <|
  hr
private theorem ltS24_sp8_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      13789 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      11725 1024 (ltS24_sp8_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_299 <|
  hr
private theorem ltS24_sp8_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      21533 1024 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      13789 1024 (ltS24_sp8_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_359 <|
  hr
private theorem ltS24_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      21533 1024 ltS24_sp8_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp8_416 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS24_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      8 60 1
      9 1 ltS24_sp8_boxes = true :=
  ltS24_sp8_ok_s0 <|
  ltS24_sp8_ok_s1 <|
  ltS24_sp8_ok_s2 <|
  ltS24_sp8_ok_s3 <|
  ltS24_sp8_ok_s4 <|
  ltS24_sp8_ok_s5 <|
  ltS24_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
