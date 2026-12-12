/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS22Core

/-!
# Single Spin Chunk 1 for `[0.5040, 0.5044] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS22` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS22_sp4_0 :
    ltS22_boxOk 4 ⟨2560, 2561, 512, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_1 :
    ltS22_boxOk 4 ⟨5122, 5123, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_2 :
    ltS22_boxOk 4 ⟨5123, 5124, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_3 :
    ltS22_boxOk 4 ⟨5124, 5125, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_4 :
    ltS22_boxOk 4 ⟨5125, 5126, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_5 :
    ltS22_boxOk 4 ⟨5126, 5127, 1024, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_6 :
    ltS22_boxOk 4 ⟨10254, 10255, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_7 :
    ltS22_boxOk 4 ⟨10255, 10256, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_8 :
    ltS22_boxOk 4 ⟨10256, 10257, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_9 :
    ltS22_boxOk 4 ⟨10257, 10259, 2048, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_10 :
    ltS22_boxOk 4 ⟨10259, 10261, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_11 :
    ltS22_boxOk 4 ⟨10261, 10263, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_12 :
    ltS22_boxOk 4 ⟨10263, 10265, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_13 :
    ltS22_boxOk 4 ⟨10265, 10267, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_14 :
    ltS22_boxOk 4 ⟨10267, 10271, 2048, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_15 :
    ltS22_boxOk 4 ⟨10271, 10275, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_16 :
    ltS22_boxOk 4 ⟨10275, 10279, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_17 :
    ltS22_boxOk 4 ⟨10279, 10283, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_18 :
    ltS22_boxOk 4 ⟨10283, 10287, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_19 :
    ltS22_boxOk 4 ⟨10287, 10291, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_20 :
    ltS22_boxOk 4 ⟨10291, 10299, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_21 :
    ltS22_boxOk 4 ⟨10299, 10307, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_22 :
    ltS22_boxOk 4 ⟨10307, 10315, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_23 :
    ltS22_boxOk 4 ⟨10315, 10323, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_24 :
    ltS22_boxOk 4 ⟨10323, 10331, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_25 :
    ltS22_boxOk 4 ⟨10331, 10339, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_26 :
    ltS22_boxOk 4 ⟨10339, 10347, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_27 :
    ltS22_boxOk 4 ⟨10347, 10355, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_28 :
    ltS22_boxOk 4 ⟨10355, 10371, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_29 :
    ltS22_boxOk 4 ⟨10371, 10387, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_30 :
    ltS22_boxOk 4 ⟨10387, 10403, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_31 :
    ltS22_boxOk 4 ⟨10403, 10419, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_32 :
    ltS22_boxOk 4 ⟨10419, 10435, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_33 :
    ltS22_boxOk 4 ⟨10435, 10451, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_34 :
    ltS22_boxOk 4 ⟨10451, 10467, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_35 :
    ltS22_boxOk 4 ⟨10467, 10483, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_36 :
    ltS22_boxOk 4 ⟨10483, 10499, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_37 :
    ltS22_boxOk 4 ⟨10499, 10515, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_38 :
    ltS22_boxOk 4 ⟨10515, 10531, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_39 :
    ltS22_boxOk 4 ⟨10531, 10547, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_40 :
    ltS22_boxOk 4 ⟨10547, 10579, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_41 :
    ltS22_boxOk 4 ⟨10579, 10611, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_42 :
    ltS22_boxOk 4 ⟨10611, 10643, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_43 :
    ltS22_boxOk 4 ⟨10643, 10675, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_44 :
    ltS22_boxOk 4 ⟨10675, 10707, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_45 :
    ltS22_boxOk 4 ⟨10707, 10739, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_46 :
    ltS22_boxOk 4 ⟨10739, 10771, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_47 :
    ltS22_boxOk 4 ⟨10771, 10803, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_48 :
    ltS22_boxOk 4 ⟨10803, 10835, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_49 :
    ltS22_boxOk 4 ⟨10835, 10867, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_50 :
    ltS22_boxOk 4 ⟨10867, 10899, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_51 :
    ltS22_boxOk 4 ⟨10899, 10931, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_52 :
    ltS22_boxOk 4 ⟨10931, 10963, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_53 :
    ltS22_boxOk 4 ⟨10963, 10995, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_54 :
    ltS22_boxOk 4 ⟨10995, 11027, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_55 :
    ltS22_boxOk 4 ⟨11027, 11059, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_56 :
    ltS22_boxOk 4 ⟨11059, 11091, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_57 :
    ltS22_boxOk 4 ⟨11091, 11123, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_58 :
    ltS22_boxOk 4 ⟨11123, 11155, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_59 :
    ltS22_boxOk 4 ⟨11155, 11187, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_60 :
    ltS22_boxOk 4 ⟨11187, 11219, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_61 :
    ltS22_boxOk 4 ⟨11219, 11251, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_62 :
    ltS22_boxOk 4 ⟨11251, 11283, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_63 :
    ltS22_boxOk 4 ⟨11283, 11315, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_64 :
    ltS22_boxOk 4 ⟨11315, 11347, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_65 :
    ltS22_boxOk 4 ⟨11347, 11411, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_66 :
    ltS22_boxOk 4 ⟨11411, 11475, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_67 :
    ltS22_boxOk 4 ⟨11475, 11539, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_68 :
    ltS22_boxOk 4 ⟨11539, 11603, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_69 :
    ltS22_boxOk 4 ⟨11603, 11667, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_70 :
    ltS22_boxOk 4 ⟨11667, 11731, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_71 :
    ltS22_boxOk 4 ⟨11731, 11795, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_72 :
    ltS22_boxOk 4 ⟨11795, 11859, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_73 :
    ltS22_boxOk 4 ⟨11859, 11923, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_74 :
    ltS22_boxOk 4 ⟨11923, 11987, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_75 :
    ltS22_boxOk 4 ⟨11987, 12051, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_76 :
    ltS22_boxOk 4 ⟨12051, 12115, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_77 :
    ltS22_boxOk 4 ⟨12115, 12179, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_78 :
    ltS22_boxOk 4 ⟨12179, 12243, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_79 :
    ltS22_boxOk 4 ⟨12243, 12307, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_80 :
    ltS22_boxOk 4 ⟨12307, 12371, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_81 :
    ltS22_boxOk 4 ⟨12371, 12435, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_82 :
    ltS22_boxOk 4 ⟨12435, 12499, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_83 :
    ltS22_boxOk 4 ⟨12499, 12563, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_84 :
    ltS22_boxOk 4 ⟨12563, 12627, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_85 :
    ltS22_boxOk 4 ⟨12627, 12691, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_86 :
    ltS22_boxOk 4 ⟨12691, 12755, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_87 :
    ltS22_boxOk 4 ⟨12755, 12819, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_88 :
    ltS22_boxOk 4 ⟨12819, 12883, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_89 :
    ltS22_boxOk 4 ⟨12883, 12947, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_90 :
    ltS22_boxOk 4 ⟨12947, 13011, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_91 :
    ltS22_boxOk 4 ⟨13011, 13075, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_92 :
    ltS22_boxOk 4 ⟨13075, 13139, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_93 :
    ltS22_boxOk 4 ⟨13139, 13203, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_94 :
    ltS22_boxOk 4 ⟨13203, 13267, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_95 :
    ltS22_boxOk 4 ⟨13267, 13299, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_96 :
    ltS22_boxOk 4 ⟨13299, 13331, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_97 :
    ltS22_boxOk 4 ⟨13331, 13363, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_98 :
    ltS22_boxOk 4 ⟨13363, 13395, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_99 :
    ltS22_boxOk 4 ⟨13395, 13427, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_100 :
    ltS22_boxOk 4 ⟨13427, 13459, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_101 :
    ltS22_boxOk 4 ⟨13459, 13491, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_102 :
    ltS22_boxOk 4 ⟨13491, 13523, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_103 :
    ltS22_boxOk 4 ⟨13523, 13555, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_104 :
    ltS22_boxOk 4 ⟨13555, 13587, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_105 :
    ltS22_boxOk 4 ⟨13587, 13619, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_106 :
    ltS22_boxOk 4 ⟨13619, 13651, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_107 :
    ltS22_boxOk 4 ⟨13651, 13683, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_108 :
    ltS22_boxOk 4 ⟨13683, 13715, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_109 :
    ltS22_boxOk 4 ⟨13715, 13747, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_110 :
    ltS22_boxOk 4 ⟨13747, 13779, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_111 :
    ltS22_boxOk 4 ⟨13779, 13811, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_112 :
    ltS22_boxOk 4 ⟨13811, 13843, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_113 :
    ltS22_boxOk 4 ⟨13843, 13875, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_114 :
    ltS22_boxOk 4 ⟨13875, 13907, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_115 :
    ltS22_boxOk 4 ⟨13907, 13939, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_116 :
    ltS22_boxOk 4 ⟨13939, 13971, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_117 :
    ltS22_boxOk 4 ⟨13971, 14003, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_118 :
    ltS22_boxOk 4 ⟨14003, 14035, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_119 :
    ltS22_boxOk 4 ⟨14035, 14067, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_120 :
    ltS22_boxOk 4 ⟨14067, 14099, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_121 :
    ltS22_boxOk 4 ⟨14099, 14131, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_122 :
    ltS22_boxOk 4 ⟨14131, 14163, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_123 :
    ltS22_boxOk 4 ⟨14163, 14195, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_124 :
    ltS22_boxOk 4 ⟨14195, 14227, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_125 :
    ltS22_boxOk 4 ⟨14227, 14259, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_126 :
    ltS22_boxOk 4 ⟨14259, 14291, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_127 :
    ltS22_boxOk 4 ⟨14291, 14323, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_128 :
    ltS22_boxOk 4 ⟨14323, 14355, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_129 :
    ltS22_boxOk 4 ⟨14355, 14387, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_130 :
    ltS22_boxOk 4 ⟨14387, 14419, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_131 :
    ltS22_boxOk 4 ⟨14419, 14451, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_132 :
    ltS22_boxOk 4 ⟨14451, 14483, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_133 :
    ltS22_boxOk 4 ⟨14483, 14515, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_134 :
    ltS22_boxOk 4 ⟨14515, 14547, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_135 :
    ltS22_boxOk 4 ⟨14547, 14579, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_136 :
    ltS22_boxOk 4 ⟨14579, 14595, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_137 :
    ltS22_boxOk 4 ⟨14595, 14611, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_138 :
    ltS22_boxOk 4 ⟨14611, 14627, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_139 :
    ltS22_boxOk 4 ⟨14627, 14643, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_140 :
    ltS22_boxOk 4 ⟨14643, 14659, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_141 :
    ltS22_boxOk 4 ⟨14659, 14675, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_142 :
    ltS22_boxOk 4 ⟨14675, 14691, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_143 :
    ltS22_boxOk 4 ⟨14691, 14707, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_144 :
    ltS22_boxOk 4 ⟨14707, 14723, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_145 :
    ltS22_boxOk 4 ⟨14723, 14739, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_146 :
    ltS22_boxOk 4 ⟨14739, 14755, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_147 :
    ltS22_boxOk 4 ⟨14755, 14771, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_148 :
    ltS22_boxOk 4 ⟨14771, 14787, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_149 :
    ltS22_boxOk 4 ⟨14787, 14803, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_150 :
    ltS22_boxOk 4 ⟨14803, 14819, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_151 :
    ltS22_boxOk 4 ⟨14819, 14835, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_152 :
    ltS22_boxOk 4 ⟨14835, 14851, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_153 :
    ltS22_boxOk 4 ⟨14851, 14867, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_154 :
    ltS22_boxOk 4 ⟨14867, 14883, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_155 :
    ltS22_boxOk 4 ⟨14883, 14899, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_156 :
    ltS22_boxOk 4 ⟨14899, 14915, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_157 :
    ltS22_boxOk 4 ⟨14915, 14931, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_158 :
    ltS22_boxOk 4 ⟨14931, 14947, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_159 :
    ltS22_boxOk 4 ⟨14947, 14963, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_160 :
    ltS22_boxOk 4 ⟨14963, 14979, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_161 :
    ltS22_boxOk 4 ⟨14979, 14995, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_162 :
    ltS22_boxOk 4 ⟨14995, 15011, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_163 :
    ltS22_boxOk 4 ⟨15011, 15027, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_164 :
    ltS22_boxOk 4 ⟨15027, 15043, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_165 :
    ltS22_boxOk 4 ⟨15043, 15059, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_166 :
    ltS22_boxOk 4 ⟨15059, 15075, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_167 :
    ltS22_boxOk 4 ⟨15075, 15091, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_168 :
    ltS22_boxOk 4 ⟨15091, 15107, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_169 :
    ltS22_boxOk 4 ⟨15107, 15123, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_170 :
    ltS22_boxOk 4 ⟨15123, 15139, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_171 :
    ltS22_boxOk 4 ⟨15139, 15155, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_172 :
    ltS22_boxOk 4 ⟨15155, 15171, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_173 :
    ltS22_boxOk 4 ⟨15171, 15187, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_174 :
    ltS22_boxOk 4 ⟨15187, 15203, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_175 :
    ltS22_boxOk 4 ⟨15203, 15219, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_176 :
    ltS22_boxOk 4 ⟨15219, 15235, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_177 :
    ltS22_boxOk 4 ⟨15235, 15251, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_178 :
    ltS22_boxOk 4 ⟨15251, 15267, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_179 :
    ltS22_boxOk 4 ⟨15267, 15283, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_180 :
    ltS22_boxOk 4 ⟨15283, 15299, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_181 :
    ltS22_boxOk 4 ⟨15299, 15315, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_182 :
    ltS22_boxOk 4 ⟨15315, 15331, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_183 :
    ltS22_boxOk 4 ⟨15331, 15347, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_184 :
    ltS22_boxOk 4 ⟨15347, 15363, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_185 :
    ltS22_boxOk 4 ⟨15363, 15379, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_186 :
    ltS22_boxOk 4 ⟨15379, 15395, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_187 :
    ltS22_boxOk 4 ⟨15395, 15411, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_188 :
    ltS22_boxOk 4 ⟨15411, 15427, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_189 :
    ltS22_boxOk 4 ⟨15427, 15443, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_190 :
    ltS22_boxOk 4 ⟨15443, 15459, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_191 :
    ltS22_boxOk 4 ⟨15459, 15475, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_192 :
    ltS22_boxOk 4 ⟨15475, 15491, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_193 :
    ltS22_boxOk 4 ⟨15491, 15507, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_194 :
    ltS22_boxOk 4 ⟨15507, 15523, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_195 :
    ltS22_boxOk 4 ⟨15523, 15539, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_196 :
    ltS22_boxOk 4 ⟨15539, 15555, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_197 :
    ltS22_boxOk 4 ⟨15555, 15571, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_198 :
    ltS22_boxOk 4 ⟨15571, 15587, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_199 :
    ltS22_boxOk 4 ⟨15587, 15603, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_200 :
    ltS22_boxOk 4 ⟨15603, 15619, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_201 :
    ltS22_boxOk 4 ⟨15619, 15635, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_202 :
    ltS22_boxOk 4 ⟨15635, 15651, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_203 :
    ltS22_boxOk 4 ⟨15651, 15667, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_204 :
    ltS22_boxOk 4 ⟨15667, 15683, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_205 :
    ltS22_boxOk 4 ⟨15683, 15699, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_206 :
    ltS22_boxOk 4 ⟨15699, 15715, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_207 :
    ltS22_boxOk 4 ⟨15715, 15731, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_208 :
    ltS22_boxOk 4 ⟨15731, 15747, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_209 :
    ltS22_boxOk 4 ⟨15747, 15763, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_210 :
    ltS22_boxOk 4 ⟨15763, 15795, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_211 :
    ltS22_boxOk 4 ⟨15795, 15827, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_212 :
    ltS22_boxOk 4 ⟨15827, 15859, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_213 :
    ltS22_boxOk 4 ⟨15859, 15891, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_214 :
    ltS22_boxOk 4 ⟨15891, 15923, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_215 :
    ltS22_boxOk 4 ⟨15923, 15955, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_216 :
    ltS22_boxOk 4 ⟨15955, 15987, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_217 :
    ltS22_boxOk 4 ⟨15987, 16019, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_218 :
    ltS22_boxOk 4 ⟨16019, 16051, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_219 :
    ltS22_boxOk 4 ⟨16051, 16083, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_220 :
    ltS22_boxOk 4 ⟨16083, 16115, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_221 :
    ltS22_boxOk 4 ⟨16115, 16147, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_222 :
    ltS22_boxOk 4 ⟨16147, 16179, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_223 :
    ltS22_boxOk 4 ⟨16179, 16211, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_224 :
    ltS22_boxOk 4 ⟨16211, 16243, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_225 :
    ltS22_boxOk 4 ⟨16243, 16275, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_226 :
    ltS22_boxOk 4 ⟨16275, 16307, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_227 :
    ltS22_boxOk 4 ⟨16307, 16339, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_228 :
    ltS22_boxOk 4 ⟨16339, 16371, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_229 :
    ltS22_boxOk 4 ⟨16371, 16403, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_230 :
    ltS22_boxOk 4 ⟨16403, 16435, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_231 :
    ltS22_boxOk 4 ⟨16435, 16467, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_232 :
    ltS22_boxOk 4 ⟨16467, 16499, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_233 :
    ltS22_boxOk 4 ⟨16499, 16531, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_234 :
    ltS22_boxOk 4 ⟨16531, 16563, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_235 :
    ltS22_boxOk 4 ⟨16563, 16595, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_236 :
    ltS22_boxOk 4 ⟨16595, 16627, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_237 :
    ltS22_boxOk 4 ⟨16627, 16659, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_238 :
    ltS22_boxOk 4 ⟨16659, 16691, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_239 :
    ltS22_boxOk 4 ⟨16691, 16723, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_240 :
    ltS22_boxOk 4 ⟨16723, 16755, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_241 :
    ltS22_boxOk 4 ⟨16755, 16787, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_242 :
    ltS22_boxOk 4 ⟨16787, 16819, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_243 :
    ltS22_boxOk 4 ⟨16819, 16851, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_244 :
    ltS22_boxOk 4 ⟨16851, 16883, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_245 :
    ltS22_boxOk 4 ⟨16883, 16915, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_246 :
    ltS22_boxOk 4 ⟨16915, 16947, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_247 :
    ltS22_boxOk 4 ⟨16947, 16979, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_248 :
    ltS22_boxOk 4 ⟨16979, 17011, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_249 :
    ltS22_boxOk 4 ⟨17011, 17043, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_250 :
    ltS22_boxOk 4 ⟨17043, 17075, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_251 :
    ltS22_boxOk 4 ⟨17075, 17107, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_252 :
    ltS22_boxOk 4 ⟨17107, 17139, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_253 :
    ltS22_boxOk 4 ⟨17139, 17171, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_254 :
    ltS22_boxOk 4 ⟨17171, 17203, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_255 :
    ltS22_boxOk 4 ⟨17203, 17235, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_256 :
    ltS22_boxOk 4 ⟨17235, 17299, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_257 :
    ltS22_boxOk 4 ⟨17299, 17363, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_258 :
    ltS22_boxOk 4 ⟨17363, 17427, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_259 :
    ltS22_boxOk 4 ⟨17427, 17491, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_260 :
    ltS22_boxOk 4 ⟨17491, 17555, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_261 :
    ltS22_boxOk 4 ⟨17555, 17619, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_262 :
    ltS22_boxOk 4 ⟨17619, 17683, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_263 :
    ltS22_boxOk 4 ⟨17683, 17747, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_264 :
    ltS22_boxOk 4 ⟨17747, 17811, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_265 :
    ltS22_boxOk 4 ⟨17811, 17875, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_266 :
    ltS22_boxOk 4 ⟨17875, 17939, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_267 :
    ltS22_boxOk 4 ⟨17939, 18003, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_268 :
    ltS22_boxOk 4 ⟨18003, 18067, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_269 :
    ltS22_boxOk 4 ⟨18067, 18131, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_270 :
    ltS22_boxOk 4 ⟨18131, 18195, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_271 :
    ltS22_boxOk 4 ⟨18195, 18259, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_272 :
    ltS22_boxOk 4 ⟨18259, 18323, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_273 :
    ltS22_boxOk 4 ⟨18323, 18387, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_274 :
    ltS22_boxOk 4 ⟨18387, 18451, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_275 :
    ltS22_boxOk 4 ⟨18451, 18515, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_276 :
    ltS22_boxOk 4 ⟨18515, 18579, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_277 :
    ltS22_boxOk 4 ⟨18579, 18643, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_278 :
    ltS22_boxOk 4 ⟨18643, 18707, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_279 :
    ltS22_boxOk 4 ⟨18707, 18771, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_280 :
    ltS22_boxOk 4 ⟨18771, 18835, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_281 :
    ltS22_boxOk 4 ⟨18835, 18899, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_282 :
    ltS22_boxOk 4 ⟨18899, 18963, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_283 :
    ltS22_boxOk 4 ⟨18963, 19027, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_284 :
    ltS22_boxOk 4 ⟨19027, 19091, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_285 :
    ltS22_boxOk 4 ⟨19091, 19155, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_286 :
    ltS22_boxOk 4 ⟨19155, 19219, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_287 :
    ltS22_boxOk 4 ⟨19219, 19283, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_288 :
    ltS22_boxOk 4 ⟨19283, 19347, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_289 :
    ltS22_boxOk 4 ⟨19347, 19411, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_290 :
    ltS22_boxOk 4 ⟨19411, 19475, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_291 :
    ltS22_boxOk 4 ⟨19475, 19539, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_292 :
    ltS22_boxOk 4 ⟨19539, 19603, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_293 :
    ltS22_boxOk 4 ⟨19603, 19667, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_294 :
    ltS22_boxOk 4 ⟨19667, 19731, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_295 :
    ltS22_boxOk 4 ⟨19731, 19795, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_296 :
    ltS22_boxOk 4 ⟨19795, 19859, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_297 :
    ltS22_boxOk 4 ⟨19859, 19923, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_298 :
    ltS22_boxOk 4 ⟨19923, 19987, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_299 :
    ltS22_boxOk 4 ⟨19987, 20051, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_300 :
    ltS22_boxOk 4 ⟨20051, 20115, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_301 :
    ltS22_boxOk 4 ⟨20115, 20179, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_302 :
    ltS22_boxOk 4 ⟨20179, 20243, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_303 :
    ltS22_boxOk 4 ⟨20243, 20307, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_304 :
    ltS22_boxOk 4 ⟨20307, 20371, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_305 :
    ltS22_boxOk 4 ⟨20371, 20435, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_306 :
    ltS22_boxOk 4 ⟨20435, 20499, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_307 :
    ltS22_boxOk 4 ⟨20499, 20563, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_308 :
    ltS22_boxOk 4 ⟨20563, 20627, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_309 :
    ltS22_boxOk 4 ⟨20627, 20691, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_310 :
    ltS22_boxOk 4 ⟨20691, 20755, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_311 :
    ltS22_boxOk 4 ⟨20755, 20819, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_312 :
    ltS22_boxOk 4 ⟨20819, 20883, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_313 :
    ltS22_boxOk 4 ⟨20883, 20947, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_314 :
    ltS22_boxOk 4 ⟨20947, 21011, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_315 :
    ltS22_boxOk 4 ⟨21011, 21075, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_316 :
    ltS22_boxOk 4 ⟨21075, 21139, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_317 :
    ltS22_boxOk 4 ⟨21139, 21203, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_318 :
    ltS22_boxOk 4 ⟨21203, 21267, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_319 :
    ltS22_boxOk 4 ⟨21267, 21331, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_320 :
    ltS22_boxOk 4 ⟨21331, 21395, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_321 :
    ltS22_boxOk 4 ⟨21395, 21459, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_322 :
    ltS22_boxOk 4 ⟨21459, 21523, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_323 :
    ltS22_boxOk 4 ⟨21523, 21587, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_324 :
    ltS22_boxOk 4 ⟨21587, 21651, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_325 :
    ltS22_boxOk 4 ⟨21651, 21715, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_326 :
    ltS22_boxOk 4 ⟨21715, 21779, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_327 :
    ltS22_boxOk 4 ⟨21779, 21843, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_328 :
    ltS22_boxOk 4 ⟨21843, 21907, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_329 :
    ltS22_boxOk 4 ⟨21907, 21971, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_330 :
    ltS22_boxOk 4 ⟨21971, 22035, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_331 :
    ltS22_boxOk 4 ⟨22035, 22099, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_332 :
    ltS22_boxOk 4 ⟨22099, 22163, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_333 :
    ltS22_boxOk 4 ⟨22163, 22227, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_334 :
    ltS22_boxOk 4 ⟨22227, 22291, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_335 :
    ltS22_boxOk 4 ⟨22291, 22355, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_336 :
    ltS22_boxOk 4 ⟨22355, 22419, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_337 :
    ltS22_boxOk 4 ⟨22419, 22483, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_338 :
    ltS22_boxOk 4 ⟨22483, 22547, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_339 :
    ltS22_boxOk 4 ⟨22547, 22611, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_340 :
    ltS22_boxOk 4 ⟨22611, 22675, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_341 :
    ltS22_boxOk 4 ⟨22675, 22739, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_342 :
    ltS22_boxOk 4 ⟨22739, 22803, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_343 :
    ltS22_boxOk 4 ⟨22803, 22867, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_344 :
    ltS22_boxOk 4 ⟨22867, 22931, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_345 :
    ltS22_boxOk 4 ⟨22931, 22995, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_346 :
    ltS22_boxOk 4 ⟨22995, 23059, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_347 :
    ltS22_boxOk 4 ⟨23059, 23123, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_348 :
    ltS22_boxOk 4 ⟨23123, 23187, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_349 :
    ltS22_boxOk 4 ⟨23187, 23251, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_350 :
    ltS22_boxOk 4 ⟨23251, 23315, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_351 :
    ltS22_boxOk 4 ⟨23315, 23379, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_352 :
    ltS22_boxOk 4 ⟨23379, 23443, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_353 :
    ltS22_boxOk 4 ⟨23443, 23507, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_354 :
    ltS22_boxOk 4 ⟨23507, 23571, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_355 :
    ltS22_boxOk 4 ⟨23571, 23635, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_356 :
    ltS22_boxOk 4 ⟨23635, 23763, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_357 :
    ltS22_boxOk 4 ⟨23763, 23891, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_358 :
    ltS22_boxOk 4 ⟨23891, 24019, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_359 :
    ltS22_boxOk 4 ⟨24019, 24147, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_360 :
    ltS22_boxOk 4 ⟨24147, 24275, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_361 :
    ltS22_boxOk 4 ⟨24275, 24403, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_362 :
    ltS22_boxOk 4 ⟨24403, 24531, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_363 :
    ltS22_boxOk 4 ⟨24531, 24659, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_364 :
    ltS22_boxOk 4 ⟨24659, 24787, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_365 :
    ltS22_boxOk 4 ⟨24787, 24915, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_366 :
    ltS22_boxOk 4 ⟨24915, 25043, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_367 :
    ltS22_boxOk 4 ⟨25043, 25171, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_368 :
    ltS22_boxOk 4 ⟨25171, 25299, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_369 :
    ltS22_boxOk 4 ⟨25299, 25427, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_370 :
    ltS22_boxOk 4 ⟨25427, 25555, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_371 :
    ltS22_boxOk 4 ⟨25555, 25683, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_372 :
    ltS22_boxOk 4 ⟨25683, 25811, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_373 :
    ltS22_boxOk 4 ⟨25811, 25939, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_374 :
    ltS22_boxOk 4 ⟨25939, 26067, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_375 :
    ltS22_boxOk 4 ⟨26067, 26195, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_376 :
    ltS22_boxOk 4 ⟨26195, 26323, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_377 :
    ltS22_boxOk 4 ⟨26323, 26451, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_378 :
    ltS22_boxOk 4 ⟨26451, 26579, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_379 :
    ltS22_boxOk 4 ⟨26579, 26707, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_380 :
    ltS22_boxOk 4 ⟨26707, 26835, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_381 :
    ltS22_boxOk 4 ⟨26835, 26963, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_382 :
    ltS22_boxOk 4 ⟨26963, 27091, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_383 :
    ltS22_boxOk 4 ⟨27091, 27219, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_384 :
    ltS22_boxOk 4 ⟨27219, 27347, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_385 :
    ltS22_boxOk 4 ⟨27347, 27475, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_386 :
    ltS22_boxOk 4 ⟨27475, 27731, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_387 :
    ltS22_boxOk 4 ⟨27731, 27987, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_388 :
    ltS22_boxOk 4 ⟨27987, 28243, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_389 :
    ltS22_boxOk 4 ⟨28243, 28499, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_390 :
    ltS22_boxOk 4 ⟨28499, 28755, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_391 :
    ltS22_boxOk 4 ⟨28755, 29011, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_392 :
    ltS22_boxOk 4 ⟨29011, 29267, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_393 :
    ltS22_boxOk 4 ⟨29267, 29523, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_394 :
    ltS22_boxOk 4 ⟨29523, 29779, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_395 :
    ltS22_boxOk 4 ⟨29779, 30035, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_396 :
    ltS22_boxOk 4 ⟨30035, 30291, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_397 :
    ltS22_boxOk 4 ⟨30291, 30547, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_398 :
    ltS22_boxOk 4 ⟨30547, 30803, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_399 :
    ltS22_boxOk 4 ⟨30803, 31059, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_400 :
    ltS22_boxOk 4 ⟨31059, 31315, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_401 :
    ltS22_boxOk 4 ⟨31315, 31571, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_402 :
    ltS22_boxOk 4 ⟨31571, 31827, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_403 :
    ltS22_boxOk 4 ⟨31827, 32083, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_404 :
    ltS22_boxOk 4 ⟨32083, 32339, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_405 :
    ltS22_boxOk 4 ⟨32339, 32595, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_406 :
    ltS22_boxOk 4 ⟨32595, 32851, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_407 :
    ltS22_boxOk 4 ⟨32851, 33107, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_408 :
    ltS22_boxOk 4 ⟨33107, 33363, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_409 :
    ltS22_boxOk 4 ⟨33363, 33619, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_410 :
    ltS22_boxOk 4 ⟨33619, 34131, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_411 :
    ltS22_boxOk 4 ⟨34131, 34643, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_412 :
    ltS22_boxOk 4 ⟨34643, 35155, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_413 :
    ltS22_boxOk 4 ⟨35155, 35667, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_414 :
    ltS22_boxOk 4 ⟨35667, 36179, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_415 :
    ltS22_boxOk 4 ⟨36179, 36691, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_416 :
    ltS22_boxOk 4 ⟨36691, 37203, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_417 :
    ltS22_boxOk 4 ⟨37203, 37715, 2048, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_418 :
    ltS22_boxOk 4 ⟨37715, 38227, 2048, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_419 :
    ltS22_boxOk 4 ⟨38227, 38739, 2048, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_420 :
    ltS22_boxOk 4 ⟨38739, 39251, 2048, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_421 :
    ltS22_boxOk 4 ⟨39251, 39763, 2048, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_422 :
    ltS22_boxOk 4 ⟨39763, 40275, 2048, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_423 :
    ltS22_boxOk 4 ⟨40275, 40787, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_424 :
    ltS22_boxOk 4 ⟨40787, 41299, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_425 :
    ltS22_boxOk 4 ⟨41299, 41811, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_426 :
    ltS22_boxOk 4 ⟨41811, 42323, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_427 :
    ltS22_boxOk 4 ⟨42323, 42835, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_428 :
    ltS22_boxOk 4 ⟨42835, 43347, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_429 :
    ltS22_boxOk 4 ⟨43347, 43859, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_430 :
    ltS22_boxOk 4 ⟨43859, 44371, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_431 :
    ltS22_boxOk 4 ⟨44371, 44883, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_432 :
    ltS22_boxOk 4 ⟨44883, 45395, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_433 :
    ltS22_boxOk 4 ⟨45395, 46419, 2048, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_434 :
    ltS22_boxOk 4 ⟨46419, 47443, 2048, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_435 :
    ltS22_boxOk 4 ⟨47443, 48467, 2048, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_436 :
    ltS22_boxOk 4 ⟨48467, 49491, 2048, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_437 :
    ltS22_boxOk 4 ⟨49491, 50515, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_438 :
    ltS22_boxOk 4 ⟨50515, 51539, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_439 :
    ltS22_boxOk 4 ⟨51539, 52563, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_440 :
    ltS22_boxOk 4 ⟨52563, 53587, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_441 :
    ltS22_boxOk 4 ⟨53587, 54611, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_442 :
    ltS22_boxOk 4 ⟨54611, 55635, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_443 :
    ltS22_boxOk 4 ⟨55635, 56659, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_444 :
    ltS22_boxOk 4 ⟨56659, 57683, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_445 :
    ltS22_boxOk 4 ⟨57683, 58707, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_446 :
    ltS22_boxOk 4 ⟨58707, 59731, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_447 :
    ltS22_boxOk 4 ⟨59731, 60755, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_448 :
    ltS22_boxOk 4 ⟨60755, 61779, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_449 :
    ltS22_boxOk 4 ⟨61779, 62803, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_450 :
    ltS22_boxOk 4 ⟨62803, 63827, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_451 :
    ltS22_boxOk 4 ⟨63827, 64851, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_452 :
    ltS22_boxOk 4 ⟨64851, 65875, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_453 :
    ltS22_boxOk 4 ⟨65875, 66899, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_454 :
    ltS22_boxOk 4 ⟨66899, 68947, 2048, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_455 :
    ltS22_boxOk 4 ⟨68947, 70995, 2048, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_456 :
    ltS22_boxOk 4 ⟨70995, 73043, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_457 :
    ltS22_boxOk 4 ⟨73043, 75091, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_458 :
    ltS22_boxOk 4 ⟨75091, 77139, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_459 :
    ltS22_boxOk 4 ⟨77139, 79187, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_460 :
    ltS22_boxOk 4 ⟨79187, 81235, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_461 :
    ltS22_boxOk 4 ⟨81235, 83283, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_462 :
    ltS22_boxOk 4 ⟨83283, 85331, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_463 :
    ltS22_boxOk 4 ⟨85331, 87379, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_464 :
    ltS22_boxOk 4 ⟨87379, 89427, 2048, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_465 :
    ltS22_boxOk 4 ⟨89427, 91475, 2048, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_466 :
    ltS22_boxOk 4 ⟨91475, 93523, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_467 :
    ltS22_boxOk 4 ⟨93523, 95571, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_468 :
    ltS22_boxOk 4 ⟨95571, 97619, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_469 :
    ltS22_boxOk 4 ⟨97619, 99667, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_470 :
    ltS22_boxOk 4 ⟨99667, 101715, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_471 :
    ltS22_boxOk 4 ⟨101715, 103763, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_472 :
    ltS22_boxOk 4 ⟨103763, 105811, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_473 :
    ltS22_boxOk 4 ⟨105811, 107859, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_474 :
    ltS22_boxOk 4 ⟨107859, 109907, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_475 :
    ltS22_boxOk 4 ⟨109907, 114003, 2048, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_476 :
    ltS22_boxOk 4 ⟨114003, 118099, 2048, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_477 :
    ltS22_boxOk 4 ⟨236198, 240979, 4096, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_478 :
    ltS22_boxOk 4 ⟨240979, 245760, 4096, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      11187 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      5 1 (ltS22_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_59 <|
  hr
private theorem ltS22_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      14067 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      11187 2048 (ltS22_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_119 <|
  hr
private theorem ltS22_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      15283 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      14067 2048 (ltS22_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_179 <|
  hr
private theorem ltS22_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      16723 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      15283 2048 (ltS22_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_239 <|
  hr
private theorem ltS22_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      20051 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      16723 2048 (ltS22_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_299 <|
  hr
private theorem ltS22_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      24147 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      20051 2048 (ltS22_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_359 <|
  hr
private theorem ltS22_sp4_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      38739 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      24147 2048 (ltS22_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_419 <|
  hr
private theorem ltS22_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      38739 2048 ltS22_sp4_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_473 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_474 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_475 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_476 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_477 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp4_478 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS22_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      4 60 1
      5 1 ltS22_sp4_boxes = true :=
  ltS22_sp4_ok_s0 <|
  ltS22_sp4_ok_s1 <|
  ltS22_sp4_ok_s2 <|
  ltS22_sp4_ok_s3 <|
  ltS22_sp4_ok_s4 <|
  ltS22_sp4_ok_s5 <|
  ltS22_sp4_ok_s6 <|
  ltS22_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
