/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS24Core

/-!
# Single Spin Chunk 1 for `[0.5048, 0.5051] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS24` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS24_sp4_0 :
    ltS24_boxOk 4 ⟨2560, 2561, 512, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_1 :
    ltS24_boxOk 4 ⟨5122, 5123, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_2 :
    ltS24_boxOk 4 ⟨5123, 5124, 1024, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_3 :
    ltS24_boxOk 4 ⟨5124, 5125, 1024, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_4 :
    ltS24_boxOk 4 ⟨5125, 5126, 1024, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_5 :
    ltS24_boxOk 4 ⟨10252, 10253, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_6 :
    ltS24_boxOk 4 ⟨10253, 10254, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_7 :
    ltS24_boxOk 4 ⟨10254, 10255, 2048, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_8 :
    ltS24_boxOk 4 ⟨10255, 10256, 2048, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_9 :
    ltS24_boxOk 4 ⟨10256, 10257, 2048, 28, 11, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_10 :
    ltS24_boxOk 4 ⟨10257, 10258, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_11 :
    ltS24_boxOk 4 ⟨10258, 10259, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_12 :
    ltS24_boxOk 4 ⟨10259, 10261, 2048, 28, 11, 2⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_13 :
    ltS24_boxOk 4 ⟨10261, 10263, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_14 :
    ltS24_boxOk 4 ⟨10263, 10265, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_15 :
    ltS24_boxOk 4 ⟨10265, 10267, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_16 :
    ltS24_boxOk 4 ⟨10267, 10271, 2048, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_17 :
    ltS24_boxOk 4 ⟨10271, 10275, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_18 :
    ltS24_boxOk 4 ⟨10275, 10279, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_19 :
    ltS24_boxOk 4 ⟨10279, 10283, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_20 :
    ltS24_boxOk 4 ⟨10283, 10287, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_21 :
    ltS24_boxOk 4 ⟨10287, 10291, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_22 :
    ltS24_boxOk 4 ⟨10291, 10299, 2048, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_23 :
    ltS24_boxOk 4 ⟨10299, 10307, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_24 :
    ltS24_boxOk 4 ⟨10307, 10315, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_25 :
    ltS24_boxOk 4 ⟨10315, 10323, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_26 :
    ltS24_boxOk 4 ⟨10323, 10331, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_27 :
    ltS24_boxOk 4 ⟨10331, 10339, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_28 :
    ltS24_boxOk 4 ⟨10339, 10347, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_29 :
    ltS24_boxOk 4 ⟨10347, 10355, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_30 :
    ltS24_boxOk 4 ⟨10355, 10371, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_31 :
    ltS24_boxOk 4 ⟨10371, 10387, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_32 :
    ltS24_boxOk 4 ⟨10387, 10403, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_33 :
    ltS24_boxOk 4 ⟨10403, 10419, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_34 :
    ltS24_boxOk 4 ⟨10419, 10435, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_35 :
    ltS24_boxOk 4 ⟨10435, 10451, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_36 :
    ltS24_boxOk 4 ⟨10451, 10467, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_37 :
    ltS24_boxOk 4 ⟨10467, 10483, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_38 :
    ltS24_boxOk 4 ⟨10483, 10499, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_39 :
    ltS24_boxOk 4 ⟨10499, 10515, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_40 :
    ltS24_boxOk 4 ⟨10515, 10531, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_41 :
    ltS24_boxOk 4 ⟨10531, 10547, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_42 :
    ltS24_boxOk 4 ⟨10547, 10579, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_43 :
    ltS24_boxOk 4 ⟨10579, 10611, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_44 :
    ltS24_boxOk 4 ⟨10611, 10643, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_45 :
    ltS24_boxOk 4 ⟨10643, 10675, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_46 :
    ltS24_boxOk 4 ⟨10675, 10707, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_47 :
    ltS24_boxOk 4 ⟨10707, 10739, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_48 :
    ltS24_boxOk 4 ⟨10739, 10771, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_49 :
    ltS24_boxOk 4 ⟨10771, 10803, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_50 :
    ltS24_boxOk 4 ⟨10803, 10835, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_51 :
    ltS24_boxOk 4 ⟨10835, 10867, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_52 :
    ltS24_boxOk 4 ⟨10867, 10899, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_53 :
    ltS24_boxOk 4 ⟨10899, 10931, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_54 :
    ltS24_boxOk 4 ⟨10931, 10963, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_55 :
    ltS24_boxOk 4 ⟨10963, 10995, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_56 :
    ltS24_boxOk 4 ⟨10995, 11027, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_57 :
    ltS24_boxOk 4 ⟨11027, 11059, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_58 :
    ltS24_boxOk 4 ⟨11059, 11091, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_59 :
    ltS24_boxOk 4 ⟨11091, 11123, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_60 :
    ltS24_boxOk 4 ⟨11123, 11155, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_61 :
    ltS24_boxOk 4 ⟨11155, 11187, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_62 :
    ltS24_boxOk 4 ⟨11187, 11219, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_63 :
    ltS24_boxOk 4 ⟨11219, 11251, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_64 :
    ltS24_boxOk 4 ⟨11251, 11283, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_65 :
    ltS24_boxOk 4 ⟨11283, 11315, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_66 :
    ltS24_boxOk 4 ⟨11315, 11347, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_67 :
    ltS24_boxOk 4 ⟨11347, 11411, 2048, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_68 :
    ltS24_boxOk 4 ⟨11411, 11475, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_69 :
    ltS24_boxOk 4 ⟨11475, 11539, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_70 :
    ltS24_boxOk 4 ⟨11539, 11603, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_71 :
    ltS24_boxOk 4 ⟨11603, 11667, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_72 :
    ltS24_boxOk 4 ⟨11667, 11731, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_73 :
    ltS24_boxOk 4 ⟨11731, 11795, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_74 :
    ltS24_boxOk 4 ⟨11795, 11859, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_75 :
    ltS24_boxOk 4 ⟨11859, 11923, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_76 :
    ltS24_boxOk 4 ⟨11923, 11987, 2048, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_77 :
    ltS24_boxOk 4 ⟨11987, 12051, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_78 :
    ltS24_boxOk 4 ⟨12051, 12115, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_79 :
    ltS24_boxOk 4 ⟨12115, 12179, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_80 :
    ltS24_boxOk 4 ⟨12179, 12243, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_81 :
    ltS24_boxOk 4 ⟨12243, 12307, 2048, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_82 :
    ltS24_boxOk 4 ⟨12307, 12371, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_83 :
    ltS24_boxOk 4 ⟨12371, 12435, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_84 :
    ltS24_boxOk 4 ⟨12435, 12499, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_85 :
    ltS24_boxOk 4 ⟨12499, 12563, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_86 :
    ltS24_boxOk 4 ⟨12563, 12627, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_87 :
    ltS24_boxOk 4 ⟨12627, 12691, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_88 :
    ltS24_boxOk 4 ⟨12691, 12755, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_89 :
    ltS24_boxOk 4 ⟨12755, 12819, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_90 :
    ltS24_boxOk 4 ⟨12819, 12883, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_91 :
    ltS24_boxOk 4 ⟨12883, 12947, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_92 :
    ltS24_boxOk 4 ⟨12947, 13011, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_93 :
    ltS24_boxOk 4 ⟨13011, 13075, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_94 :
    ltS24_boxOk 4 ⟨13075, 13139, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_95 :
    ltS24_boxOk 4 ⟨13139, 13203, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_96 :
    ltS24_boxOk 4 ⟨13203, 13267, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_97 :
    ltS24_boxOk 4 ⟨13267, 13299, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_98 :
    ltS24_boxOk 4 ⟨13299, 13331, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_99 :
    ltS24_boxOk 4 ⟨13331, 13363, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_100 :
    ltS24_boxOk 4 ⟨13363, 13395, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_101 :
    ltS24_boxOk 4 ⟨13395, 13427, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_102 :
    ltS24_boxOk 4 ⟨13427, 13459, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_103 :
    ltS24_boxOk 4 ⟨13459, 13491, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_104 :
    ltS24_boxOk 4 ⟨13491, 13523, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_105 :
    ltS24_boxOk 4 ⟨13523, 13555, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_106 :
    ltS24_boxOk 4 ⟨13555, 13587, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_107 :
    ltS24_boxOk 4 ⟨13587, 13619, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_108 :
    ltS24_boxOk 4 ⟨13619, 13651, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_109 :
    ltS24_boxOk 4 ⟨13651, 13683, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_110 :
    ltS24_boxOk 4 ⟨13683, 13715, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_111 :
    ltS24_boxOk 4 ⟨13715, 13747, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_112 :
    ltS24_boxOk 4 ⟨13747, 13779, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_113 :
    ltS24_boxOk 4 ⟨13779, 13811, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_114 :
    ltS24_boxOk 4 ⟨13811, 13843, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_115 :
    ltS24_boxOk 4 ⟨13843, 13875, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_116 :
    ltS24_boxOk 4 ⟨13875, 13907, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_117 :
    ltS24_boxOk 4 ⟨13907, 13939, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_118 :
    ltS24_boxOk 4 ⟨13939, 13971, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_119 :
    ltS24_boxOk 4 ⟨13971, 14003, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_120 :
    ltS24_boxOk 4 ⟨14003, 14035, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_121 :
    ltS24_boxOk 4 ⟨14035, 14067, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_122 :
    ltS24_boxOk 4 ⟨14067, 14099, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_123 :
    ltS24_boxOk 4 ⟨14099, 14131, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_124 :
    ltS24_boxOk 4 ⟨14131, 14163, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_125 :
    ltS24_boxOk 4 ⟨14163, 14195, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_126 :
    ltS24_boxOk 4 ⟨14195, 14227, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_127 :
    ltS24_boxOk 4 ⟨14227, 14259, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_128 :
    ltS24_boxOk 4 ⟨14259, 14291, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_129 :
    ltS24_boxOk 4 ⟨14291, 14323, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_130 :
    ltS24_boxOk 4 ⟨14323, 14355, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_131 :
    ltS24_boxOk 4 ⟨14355, 14387, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_132 :
    ltS24_boxOk 4 ⟨14387, 14419, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_133 :
    ltS24_boxOk 4 ⟨14419, 14451, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_134 :
    ltS24_boxOk 4 ⟨14451, 14483, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_135 :
    ltS24_boxOk 4 ⟨14483, 14515, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_136 :
    ltS24_boxOk 4 ⟨14515, 14547, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_137 :
    ltS24_boxOk 4 ⟨14547, 14563, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_138 :
    ltS24_boxOk 4 ⟨14563, 14579, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_139 :
    ltS24_boxOk 4 ⟨14579, 14595, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_140 :
    ltS24_boxOk 4 ⟨14595, 14611, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_141 :
    ltS24_boxOk 4 ⟨14611, 14627, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_142 :
    ltS24_boxOk 4 ⟨14627, 14643, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_143 :
    ltS24_boxOk 4 ⟨14643, 14659, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_144 :
    ltS24_boxOk 4 ⟨14659, 14675, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_145 :
    ltS24_boxOk 4 ⟨14675, 14691, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_146 :
    ltS24_boxOk 4 ⟨14691, 14707, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_147 :
    ltS24_boxOk 4 ⟨14707, 14723, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_148 :
    ltS24_boxOk 4 ⟨14723, 14739, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_149 :
    ltS24_boxOk 4 ⟨14739, 14755, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_150 :
    ltS24_boxOk 4 ⟨14755, 14771, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_151 :
    ltS24_boxOk 4 ⟨14771, 14787, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_152 :
    ltS24_boxOk 4 ⟨14787, 14803, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_153 :
    ltS24_boxOk 4 ⟨14803, 14819, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_154 :
    ltS24_boxOk 4 ⟨14819, 14835, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_155 :
    ltS24_boxOk 4 ⟨14835, 14851, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_156 :
    ltS24_boxOk 4 ⟨14851, 14867, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_157 :
    ltS24_boxOk 4 ⟨14867, 14883, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_158 :
    ltS24_boxOk 4 ⟨14883, 14899, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_159 :
    ltS24_boxOk 4 ⟨14899, 14915, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_160 :
    ltS24_boxOk 4 ⟨14915, 14931, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_161 :
    ltS24_boxOk 4 ⟨14931, 14947, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_162 :
    ltS24_boxOk 4 ⟨14947, 14963, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_163 :
    ltS24_boxOk 4 ⟨14963, 14979, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_164 :
    ltS24_boxOk 4 ⟨14979, 14995, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_165 :
    ltS24_boxOk 4 ⟨14995, 15011, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_166 :
    ltS24_boxOk 4 ⟨15011, 15027, 2048, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_167 :
    ltS24_boxOk 4 ⟨15027, 15035, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_168 :
    ltS24_boxOk 4 ⟨15035, 15043, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_169 :
    ltS24_boxOk 4 ⟨15043, 15051, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_170 :
    ltS24_boxOk 4 ⟨15051, 15059, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_171 :
    ltS24_boxOk 4 ⟨15059, 15067, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_172 :
    ltS24_boxOk 4 ⟨15067, 15075, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_173 :
    ltS24_boxOk 4 ⟨15075, 15083, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_174 :
    ltS24_boxOk 4 ⟨15083, 15091, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_175 :
    ltS24_boxOk 4 ⟨15091, 15099, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_176 :
    ltS24_boxOk 4 ⟨15099, 15107, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_177 :
    ltS24_boxOk 4 ⟨15107, 15115, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_178 :
    ltS24_boxOk 4 ⟨15115, 15123, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_179 :
    ltS24_boxOk 4 ⟨15123, 15131, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_180 :
    ltS24_boxOk 4 ⟨15131, 15139, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_181 :
    ltS24_boxOk 4 ⟨15139, 15147, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_182 :
    ltS24_boxOk 4 ⟨15147, 15155, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_183 :
    ltS24_boxOk 4 ⟨15155, 15163, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_184 :
    ltS24_boxOk 4 ⟨15163, 15171, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_185 :
    ltS24_boxOk 4 ⟨15171, 15179, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_186 :
    ltS24_boxOk 4 ⟨15179, 15187, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_187 :
    ltS24_boxOk 4 ⟨15187, 15195, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_188 :
    ltS24_boxOk 4 ⟨15195, 15203, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_189 :
    ltS24_boxOk 4 ⟨15203, 15211, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_190 :
    ltS24_boxOk 4 ⟨15211, 15219, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_191 :
    ltS24_boxOk 4 ⟨15219, 15227, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_192 :
    ltS24_boxOk 4 ⟨15227, 15235, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_193 :
    ltS24_boxOk 4 ⟨15235, 15243, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_194 :
    ltS24_boxOk 4 ⟨15243, 15251, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_195 :
    ltS24_boxOk 4 ⟨15251, 15259, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_196 :
    ltS24_boxOk 4 ⟨15259, 15267, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_197 :
    ltS24_boxOk 4 ⟨15267, 15275, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_198 :
    ltS24_boxOk 4 ⟨15275, 15283, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_199 :
    ltS24_boxOk 4 ⟨15283, 15291, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_200 :
    ltS24_boxOk 4 ⟨15291, 15299, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_201 :
    ltS24_boxOk 4 ⟨15299, 15307, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_202 :
    ltS24_boxOk 4 ⟨15307, 15323, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_203 :
    ltS24_boxOk 4 ⟨15323, 15339, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_204 :
    ltS24_boxOk 4 ⟨15339, 15355, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_205 :
    ltS24_boxOk 4 ⟨15355, 15371, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_206 :
    ltS24_boxOk 4 ⟨15371, 15387, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_207 :
    ltS24_boxOk 4 ⟨15387, 15403, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_208 :
    ltS24_boxOk 4 ⟨15403, 15419, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_209 :
    ltS24_boxOk 4 ⟨15419, 15435, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_210 :
    ltS24_boxOk 4 ⟨15435, 15451, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_211 :
    ltS24_boxOk 4 ⟨15451, 15467, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_212 :
    ltS24_boxOk 4 ⟨15467, 15483, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_213 :
    ltS24_boxOk 4 ⟨15483, 15499, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_214 :
    ltS24_boxOk 4 ⟨15499, 15515, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_215 :
    ltS24_boxOk 4 ⟨15515, 15531, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_216 :
    ltS24_boxOk 4 ⟨15531, 15547, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_217 :
    ltS24_boxOk 4 ⟨15547, 15563, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_218 :
    ltS24_boxOk 4 ⟨15563, 15579, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_219 :
    ltS24_boxOk 4 ⟨15579, 15595, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_220 :
    ltS24_boxOk 4 ⟨15595, 15611, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_221 :
    ltS24_boxOk 4 ⟨15611, 15627, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_222 :
    ltS24_boxOk 4 ⟨15627, 15643, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_223 :
    ltS24_boxOk 4 ⟨15643, 15659, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_224 :
    ltS24_boxOk 4 ⟨15659, 15675, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_225 :
    ltS24_boxOk 4 ⟨15675, 15691, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_226 :
    ltS24_boxOk 4 ⟨15691, 15707, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_227 :
    ltS24_boxOk 4 ⟨15707, 15723, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_228 :
    ltS24_boxOk 4 ⟨15723, 15739, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_229 :
    ltS24_boxOk 4 ⟨15739, 15755, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_230 :
    ltS24_boxOk 4 ⟨15755, 15771, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_231 :
    ltS24_boxOk 4 ⟨15771, 15787, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_232 :
    ltS24_boxOk 4 ⟨15787, 15819, 2048, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_233 :
    ltS24_boxOk 4 ⟨15819, 15851, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_234 :
    ltS24_boxOk 4 ⟨15851, 15883, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_235 :
    ltS24_boxOk 4 ⟨15883, 15915, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_236 :
    ltS24_boxOk 4 ⟨15915, 15947, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_237 :
    ltS24_boxOk 4 ⟨15947, 15979, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_238 :
    ltS24_boxOk 4 ⟨15979, 16011, 2048, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_239 :
    ltS24_boxOk 4 ⟨16011, 16043, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_240 :
    ltS24_boxOk 4 ⟨16043, 16075, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_241 :
    ltS24_boxOk 4 ⟨16075, 16107, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_242 :
    ltS24_boxOk 4 ⟨16107, 16139, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_243 :
    ltS24_boxOk 4 ⟨16139, 16171, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_244 :
    ltS24_boxOk 4 ⟨16171, 16203, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_245 :
    ltS24_boxOk 4 ⟨16203, 16235, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_246 :
    ltS24_boxOk 4 ⟨16235, 16267, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_247 :
    ltS24_boxOk 4 ⟨16267, 16299, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_248 :
    ltS24_boxOk 4 ⟨16299, 16331, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_249 :
    ltS24_boxOk 4 ⟨16331, 16363, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_250 :
    ltS24_boxOk 4 ⟨16363, 16395, 2048, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_251 :
    ltS24_boxOk 4 ⟨16395, 16427, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_252 :
    ltS24_boxOk 4 ⟨16427, 16459, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_253 :
    ltS24_boxOk 4 ⟨16459, 16491, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_254 :
    ltS24_boxOk 4 ⟨16491, 16523, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_255 :
    ltS24_boxOk 4 ⟨16523, 16555, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_256 :
    ltS24_boxOk 4 ⟨16555, 16587, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_257 :
    ltS24_boxOk 4 ⟨16587, 16619, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_258 :
    ltS24_boxOk 4 ⟨16619, 16651, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_259 :
    ltS24_boxOk 4 ⟨16651, 16683, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_260 :
    ltS24_boxOk 4 ⟨16683, 16715, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_261 :
    ltS24_boxOk 4 ⟨16715, 16747, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_262 :
    ltS24_boxOk 4 ⟨16747, 16779, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_263 :
    ltS24_boxOk 4 ⟨16779, 16811, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_264 :
    ltS24_boxOk 4 ⟨16811, 16843, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_265 :
    ltS24_boxOk 4 ⟨16843, 16875, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_266 :
    ltS24_boxOk 4 ⟨16875, 16907, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_267 :
    ltS24_boxOk 4 ⟨16907, 16939, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_268 :
    ltS24_boxOk 4 ⟨16939, 16971, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_269 :
    ltS24_boxOk 4 ⟨16971, 17003, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_270 :
    ltS24_boxOk 4 ⟨17003, 17035, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_271 :
    ltS24_boxOk 4 ⟨17035, 17067, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_272 :
    ltS24_boxOk 4 ⟨17067, 17099, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_273 :
    ltS24_boxOk 4 ⟨17099, 17131, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_274 :
    ltS24_boxOk 4 ⟨17131, 17163, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_275 :
    ltS24_boxOk 4 ⟨17163, 17195, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_276 :
    ltS24_boxOk 4 ⟨17195, 17227, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_277 :
    ltS24_boxOk 4 ⟨17227, 17291, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_278 :
    ltS24_boxOk 4 ⟨17291, 17355, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_279 :
    ltS24_boxOk 4 ⟨17355, 17419, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_280 :
    ltS24_boxOk 4 ⟨17419, 17483, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_281 :
    ltS24_boxOk 4 ⟨17483, 17547, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_282 :
    ltS24_boxOk 4 ⟨17547, 17611, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_283 :
    ltS24_boxOk 4 ⟨17611, 17675, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_284 :
    ltS24_boxOk 4 ⟨17675, 17739, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_285 :
    ltS24_boxOk 4 ⟨17739, 17803, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_286 :
    ltS24_boxOk 4 ⟨17803, 17867, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_287 :
    ltS24_boxOk 4 ⟨17867, 17931, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_288 :
    ltS24_boxOk 4 ⟨17931, 17995, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_289 :
    ltS24_boxOk 4 ⟨17995, 18059, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_290 :
    ltS24_boxOk 4 ⟨18059, 18123, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_291 :
    ltS24_boxOk 4 ⟨18123, 18187, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_292 :
    ltS24_boxOk 4 ⟨18187, 18251, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_293 :
    ltS24_boxOk 4 ⟨18251, 18315, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_294 :
    ltS24_boxOk 4 ⟨18315, 18379, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_295 :
    ltS24_boxOk 4 ⟨18379, 18443, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_296 :
    ltS24_boxOk 4 ⟨18443, 18507, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_297 :
    ltS24_boxOk 4 ⟨18507, 18571, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_298 :
    ltS24_boxOk 4 ⟨18571, 18635, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_299 :
    ltS24_boxOk 4 ⟨18635, 18699, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_300 :
    ltS24_boxOk 4 ⟨18699, 18763, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_301 :
    ltS24_boxOk 4 ⟨18763, 18827, 2048, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_302 :
    ltS24_boxOk 4 ⟨18827, 18891, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_303 :
    ltS24_boxOk 4 ⟨18891, 18955, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_304 :
    ltS24_boxOk 4 ⟨18955, 19019, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_305 :
    ltS24_boxOk 4 ⟨19019, 19083, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_306 :
    ltS24_boxOk 4 ⟨19083, 19147, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_307 :
    ltS24_boxOk 4 ⟨19147, 19211, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_308 :
    ltS24_boxOk 4 ⟨19211, 19275, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_309 :
    ltS24_boxOk 4 ⟨19275, 19339, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_310 :
    ltS24_boxOk 4 ⟨19339, 19403, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_311 :
    ltS24_boxOk 4 ⟨19403, 19467, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_312 :
    ltS24_boxOk 4 ⟨19467, 19531, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_313 :
    ltS24_boxOk 4 ⟨19531, 19595, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_314 :
    ltS24_boxOk 4 ⟨19595, 19659, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_315 :
    ltS24_boxOk 4 ⟨19659, 19723, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_316 :
    ltS24_boxOk 4 ⟨19723, 19787, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_317 :
    ltS24_boxOk 4 ⟨19787, 19851, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_318 :
    ltS24_boxOk 4 ⟨19851, 19915, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_319 :
    ltS24_boxOk 4 ⟨19915, 19979, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_320 :
    ltS24_boxOk 4 ⟨19979, 20043, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_321 :
    ltS24_boxOk 4 ⟨20043, 20107, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_322 :
    ltS24_boxOk 4 ⟨20107, 20171, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_323 :
    ltS24_boxOk 4 ⟨20171, 20235, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_324 :
    ltS24_boxOk 4 ⟨20235, 20299, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_325 :
    ltS24_boxOk 4 ⟨20299, 20363, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_326 :
    ltS24_boxOk 4 ⟨20363, 20427, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_327 :
    ltS24_boxOk 4 ⟨20427, 20491, 2048, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_328 :
    ltS24_boxOk 4 ⟨20491, 20555, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_329 :
    ltS24_boxOk 4 ⟨20555, 20619, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_330 :
    ltS24_boxOk 4 ⟨20619, 20683, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_331 :
    ltS24_boxOk 4 ⟨20683, 20747, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_332 :
    ltS24_boxOk 4 ⟨20747, 20811, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_333 :
    ltS24_boxOk 4 ⟨20811, 20875, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_334 :
    ltS24_boxOk 4 ⟨20875, 20939, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_335 :
    ltS24_boxOk 4 ⟨20939, 21003, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_336 :
    ltS24_boxOk 4 ⟨21003, 21067, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_337 :
    ltS24_boxOk 4 ⟨21067, 21131, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_338 :
    ltS24_boxOk 4 ⟨21131, 21195, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_339 :
    ltS24_boxOk 4 ⟨21195, 21259, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_340 :
    ltS24_boxOk 4 ⟨21259, 21323, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_341 :
    ltS24_boxOk 4 ⟨21323, 21387, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_342 :
    ltS24_boxOk 4 ⟨21387, 21451, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_343 :
    ltS24_boxOk 4 ⟨21451, 21515, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_344 :
    ltS24_boxOk 4 ⟨21515, 21579, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_345 :
    ltS24_boxOk 4 ⟨21579, 21643, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_346 :
    ltS24_boxOk 4 ⟨21643, 21707, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_347 :
    ltS24_boxOk 4 ⟨21707, 21771, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_348 :
    ltS24_boxOk 4 ⟨21771, 21835, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_349 :
    ltS24_boxOk 4 ⟨21835, 21899, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_350 :
    ltS24_boxOk 4 ⟨21899, 21963, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_351 :
    ltS24_boxOk 4 ⟨21963, 22027, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_352 :
    ltS24_boxOk 4 ⟨22027, 22091, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_353 :
    ltS24_boxOk 4 ⟨22091, 22155, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_354 :
    ltS24_boxOk 4 ⟨22155, 22219, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_355 :
    ltS24_boxOk 4 ⟨22219, 22283, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_356 :
    ltS24_boxOk 4 ⟨22283, 22347, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_357 :
    ltS24_boxOk 4 ⟨22347, 22411, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_358 :
    ltS24_boxOk 4 ⟨22411, 22475, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_359 :
    ltS24_boxOk 4 ⟨22475, 22539, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_360 :
    ltS24_boxOk 4 ⟨22539, 22603, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_361 :
    ltS24_boxOk 4 ⟨22603, 22667, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_362 :
    ltS24_boxOk 4 ⟨22667, 22731, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_363 :
    ltS24_boxOk 4 ⟨22731, 22795, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_364 :
    ltS24_boxOk 4 ⟨22795, 22859, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_365 :
    ltS24_boxOk 4 ⟨22859, 22923, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_366 :
    ltS24_boxOk 4 ⟨22923, 22987, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_367 :
    ltS24_boxOk 4 ⟨22987, 23051, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_368 :
    ltS24_boxOk 4 ⟨23051, 23115, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_369 :
    ltS24_boxOk 4 ⟨23115, 23179, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_370 :
    ltS24_boxOk 4 ⟨23179, 23243, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_371 :
    ltS24_boxOk 4 ⟨23243, 23307, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_372 :
    ltS24_boxOk 4 ⟨23307, 23371, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_373 :
    ltS24_boxOk 4 ⟨23371, 23435, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_374 :
    ltS24_boxOk 4 ⟨23435, 23499, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_375 :
    ltS24_boxOk 4 ⟨23499, 23563, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_376 :
    ltS24_boxOk 4 ⟨23563, 23627, 2048, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_377 :
    ltS24_boxOk 4 ⟨23627, 23755, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_378 :
    ltS24_boxOk 4 ⟨23755, 23883, 2048, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_379 :
    ltS24_boxOk 4 ⟨23883, 24011, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_380 :
    ltS24_boxOk 4 ⟨24011, 24139, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_381 :
    ltS24_boxOk 4 ⟨24139, 24267, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_382 :
    ltS24_boxOk 4 ⟨24267, 24395, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_383 :
    ltS24_boxOk 4 ⟨24395, 24523, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_384 :
    ltS24_boxOk 4 ⟨24523, 24651, 2048, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_385 :
    ltS24_boxOk 4 ⟨24651, 24779, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_386 :
    ltS24_boxOk 4 ⟨24779, 24907, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_387 :
    ltS24_boxOk 4 ⟨24907, 25035, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_388 :
    ltS24_boxOk 4 ⟨25035, 25163, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_389 :
    ltS24_boxOk 4 ⟨25163, 25291, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_390 :
    ltS24_boxOk 4 ⟨25291, 25419, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_391 :
    ltS24_boxOk 4 ⟨25419, 25547, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_392 :
    ltS24_boxOk 4 ⟨25547, 25675, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_393 :
    ltS24_boxOk 4 ⟨25675, 25803, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_394 :
    ltS24_boxOk 4 ⟨25803, 25931, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_395 :
    ltS24_boxOk 4 ⟨25931, 26059, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_396 :
    ltS24_boxOk 4 ⟨26059, 26187, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_397 :
    ltS24_boxOk 4 ⟨26187, 26315, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_398 :
    ltS24_boxOk 4 ⟨26315, 26443, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_399 :
    ltS24_boxOk 4 ⟨26443, 26571, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_400 :
    ltS24_boxOk 4 ⟨26571, 26699, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_401 :
    ltS24_boxOk 4 ⟨26699, 26827, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_402 :
    ltS24_boxOk 4 ⟨26827, 26955, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_403 :
    ltS24_boxOk 4 ⟨26955, 27083, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_404 :
    ltS24_boxOk 4 ⟨27083, 27211, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_405 :
    ltS24_boxOk 4 ⟨27211, 27339, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_406 :
    ltS24_boxOk 4 ⟨27339, 27467, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_407 :
    ltS24_boxOk 4 ⟨27467, 27723, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_408 :
    ltS24_boxOk 4 ⟨27723, 27979, 2048, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_409 :
    ltS24_boxOk 4 ⟨27979, 28235, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_410 :
    ltS24_boxOk 4 ⟨28235, 28491, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_411 :
    ltS24_boxOk 4 ⟨28491, 28747, 2048, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_412 :
    ltS24_boxOk 4 ⟨28747, 29003, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_413 :
    ltS24_boxOk 4 ⟨29003, 29259, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_414 :
    ltS24_boxOk 4 ⟨29259, 29515, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_415 :
    ltS24_boxOk 4 ⟨29515, 29771, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_416 :
    ltS24_boxOk 4 ⟨29771, 30027, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_417 :
    ltS24_boxOk 4 ⟨30027, 30283, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_418 :
    ltS24_boxOk 4 ⟨30283, 30539, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_419 :
    ltS24_boxOk 4 ⟨30539, 30795, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_420 :
    ltS24_boxOk 4 ⟨30795, 31051, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_421 :
    ltS24_boxOk 4 ⟨31051, 31307, 2048, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_422 :
    ltS24_boxOk 4 ⟨31307, 31563, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_423 :
    ltS24_boxOk 4 ⟨31563, 31819, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_424 :
    ltS24_boxOk 4 ⟨31819, 32075, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_425 :
    ltS24_boxOk 4 ⟨32075, 32331, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_426 :
    ltS24_boxOk 4 ⟨32331, 32587, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_427 :
    ltS24_boxOk 4 ⟨32587, 32843, 2048, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_428 :
    ltS24_boxOk 4 ⟨32843, 33099, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_429 :
    ltS24_boxOk 4 ⟨33099, 33355, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_430 :
    ltS24_boxOk 4 ⟨33355, 33611, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_431 :
    ltS24_boxOk 4 ⟨33611, 33867, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_432 :
    ltS24_boxOk 4 ⟨33867, 34379, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_433 :
    ltS24_boxOk 4 ⟨34379, 34891, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_434 :
    ltS24_boxOk 4 ⟨34891, 35403, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_435 :
    ltS24_boxOk 4 ⟨35403, 35915, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_436 :
    ltS24_boxOk 4 ⟨35915, 36427, 2048, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_437 :
    ltS24_boxOk 4 ⟨36427, 36939, 2048, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_438 :
    ltS24_boxOk 4 ⟨36939, 37451, 2048, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_439 :
    ltS24_boxOk 4 ⟨37451, 37963, 2048, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_440 :
    ltS24_boxOk 4 ⟨37963, 38475, 2048, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_441 :
    ltS24_boxOk 4 ⟨38475, 38987, 2048, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_442 :
    ltS24_boxOk 4 ⟨38987, 39499, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_443 :
    ltS24_boxOk 4 ⟨39499, 40011, 2048, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_444 :
    ltS24_boxOk 4 ⟨40011, 40523, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_445 :
    ltS24_boxOk 4 ⟨40523, 41035, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_446 :
    ltS24_boxOk 4 ⟨41035, 41547, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_447 :
    ltS24_boxOk 4 ⟨41547, 42059, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_448 :
    ltS24_boxOk 4 ⟨42059, 42571, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_449 :
    ltS24_boxOk 4 ⟨42571, 43083, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_450 :
    ltS24_boxOk 4 ⟨43083, 43595, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_451 :
    ltS24_boxOk 4 ⟨43595, 44107, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_452 :
    ltS24_boxOk 4 ⟨44107, 44619, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_453 :
    ltS24_boxOk 4 ⟨44619, 45131, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_454 :
    ltS24_boxOk 4 ⟨45131, 46155, 2048, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_455 :
    ltS24_boxOk 4 ⟨46155, 47179, 2048, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_456 :
    ltS24_boxOk 4 ⟨47179, 48203, 2048, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_457 :
    ltS24_boxOk 4 ⟨48203, 49227, 2048, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_458 :
    ltS24_boxOk 4 ⟨49227, 50251, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_459 :
    ltS24_boxOk 4 ⟨50251, 51275, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_460 :
    ltS24_boxOk 4 ⟨51275, 52299, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_461 :
    ltS24_boxOk 4 ⟨52299, 53323, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_462 :
    ltS24_boxOk 4 ⟨53323, 54347, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_463 :
    ltS24_boxOk 4 ⟨54347, 55371, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_464 :
    ltS24_boxOk 4 ⟨55371, 56395, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_465 :
    ltS24_boxOk 4 ⟨56395, 57419, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_466 :
    ltS24_boxOk 4 ⟨57419, 58443, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_467 :
    ltS24_boxOk 4 ⟨58443, 59467, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_468 :
    ltS24_boxOk 4 ⟨59467, 60491, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_469 :
    ltS24_boxOk 4 ⟨60491, 61515, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_470 :
    ltS24_boxOk 4 ⟨61515, 62539, 2048, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_471 :
    ltS24_boxOk 4 ⟨62539, 63563, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_472 :
    ltS24_boxOk 4 ⟨63563, 64587, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_473 :
    ltS24_boxOk 4 ⟨64587, 65611, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_474 :
    ltS24_boxOk 4 ⟨65611, 66635, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_475 :
    ltS24_boxOk 4 ⟨66635, 67659, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_476 :
    ltS24_boxOk 4 ⟨67659, 69707, 2048, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_477 :
    ltS24_boxOk 4 ⟨69707, 71755, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_478 :
    ltS24_boxOk 4 ⟨71755, 73803, 2048, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_479 :
    ltS24_boxOk 4 ⟨73803, 75851, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_480 :
    ltS24_boxOk 4 ⟨75851, 77899, 2048, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_481 :
    ltS24_boxOk 4 ⟨77899, 79947, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_482 :
    ltS24_boxOk 4 ⟨79947, 81995, 2048, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_483 :
    ltS24_boxOk 4 ⟨81995, 84043, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_484 :
    ltS24_boxOk 4 ⟨84043, 86091, 2048, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_485 :
    ltS24_boxOk 4 ⟨86091, 88139, 2048, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_486 :
    ltS24_boxOk 4 ⟨88139, 90187, 2048, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_487 :
    ltS24_boxOk 4 ⟨90187, 92235, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_488 :
    ltS24_boxOk 4 ⟨92235, 94283, 2048, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_489 :
    ltS24_boxOk 4 ⟨94283, 96331, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_490 :
    ltS24_boxOk 4 ⟨96331, 98379, 2048, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_491 :
    ltS24_boxOk 4 ⟨98379, 100427, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_492 :
    ltS24_boxOk 4 ⟨100427, 102475, 2048, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_493 :
    ltS24_boxOk 4 ⟨102475, 104523, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_494 :
    ltS24_boxOk 4 ⟨104523, 106571, 2048, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_495 :
    ltS24_boxOk 4 ⟨106571, 108619, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_496 :
    ltS24_boxOk 4 ⟨108619, 110667, 2048, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_497 :
    ltS24_boxOk 4 ⟨110667, 114763, 2048, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_498 :
    ltS24_boxOk 4 ⟨229526, 237643, 4096, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_499 :
    ltS24_boxOk 4 ⟨237643, 245760, 4096, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      11123 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      5 1 (ltS24_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_59 <|
  hr
private theorem ltS24_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      14003 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      11123 2048 (ltS24_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_119 <|
  hr
private theorem ltS24_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      15131 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      14003 2048 (ltS24_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_179 <|
  hr
private theorem ltS24_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      16043 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      15131 2048 (ltS24_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_239 <|
  hr
private theorem ltS24_sp4_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      18699 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      16043 2048 (ltS24_sp4_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_299 <|
  hr
private theorem ltS24_sp4_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      22539 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      18699 2048 (ltS24_sp4_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_359 <|
  hr
private theorem ltS24_sp4_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      30795 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      22539 2048 (ltS24_sp4_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_419 <|
  hr
private theorem ltS24_sp4_ok_s7 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      75851 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      30795 2048 (ltS24_sp4_boxes_c7 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_457 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_458 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_459 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_460 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_461 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_462 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_463 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_464 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_465 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_466 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_467 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_468 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_469 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_470 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_471 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_472 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_473 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_474 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_475 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_476 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_477 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_478 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_479 <|
  hr
private theorem ltS24_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      75851 2048 ltS24_sp4_boxes_c8 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_480 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_481 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_482 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_483 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_484 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_485 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_486 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_487 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_488 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_489 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_490 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_491 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_492 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_493 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_494 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_495 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_496 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_497 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_498 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp4_499 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS24_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      4 60 1
      5 1 ltS24_sp4_boxes = true :=
  ltS24_sp4_ok_s0 <|
  ltS24_sp4_ok_s1 <|
  ltS24_sp4_ok_s2 <|
  ltS24_sp4_ok_s3 <|
  ltS24_sp4_ok_s4 <|
  ltS24_sp4_ok_s5 <|
  ltS24_sp4_ok_s6 <|
  ltS24_sp4_ok_s7 <|
  ltS24_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
