/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP130Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,4099/8000]x[2063/1600,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp130_od2_s0_0 :
    pcp130_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_1 :
    pcp130_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_2 :
    pcp130_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_3 :
    pcp130_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_4 :
    pcp130_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_5 :
    pcp130_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_6 :
    pcp130_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_7 :
    pcp130_odBoxOk 2
      ⟨107, 108, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_8 :
    pcp130_odBoxOk 2
      ⟨108, 109, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_9 :
    pcp130_odBoxOk 2
      ⟨109, 110, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_10 :
    pcp130_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_11 :
    pcp130_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_12 :
    pcp130_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_13 :
    pcp130_odBoxOk 2
      ⟨225, 226, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_14 :
    pcp130_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_15 :
    pcp130_odBoxOk 2
      ⟨227, 228, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_16 :
    pcp130_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_17 :
    pcp130_odBoxOk 2
      ⟨115, 116, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_18 :
    pcp130_odBoxOk 2
      ⟨116, 117, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_19 :
    pcp130_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_20 :
    pcp130_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_21 :
    pcp130_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_22 :
    pcp130_odBoxOk 2
      ⟨120, 121, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_23 :
    pcp130_odBoxOk 2
      ⟨121, 122, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_24 :
    pcp130_odBoxOk 2
      ⟨122, 123, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_25 :
    pcp130_odBoxOk 2
      ⟨123, 124, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_26 :
    pcp130_odBoxOk 2
      ⟨124, 125, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_27 :
    pcp130_odBoxOk 2
      ⟨125, 126, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_28 :
    pcp130_odBoxOk 2
      ⟨126, 127, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_29 :
    pcp130_odBoxOk 2
      ⟨127, 128, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_30 :
    pcp130_odBoxOk 2
      ⟨128, 129, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_31 :
    pcp130_odBoxOk 2
      ⟨129, 130, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_32 :
    pcp130_odBoxOk 2
      ⟨130, 131, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_33 :
    pcp130_odBoxOk 2
      ⟨131, 132, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_34 :
    pcp130_odBoxOk 2
      ⟨132, 133, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_35 :
    pcp130_odBoxOk 2
      ⟨133, 134, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_36 :
    pcp130_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_37 :
    pcp130_odBoxOk 2
      ⟨135, 136, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_38 :
    pcp130_odBoxOk 2
      ⟨136, 137, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_39 :
    pcp130_odBoxOk 2
      ⟨137, 138, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_40 :
    pcp130_odBoxOk 2
      ⟨138, 139, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_41 :
    pcp130_odBoxOk 2
      ⟨139, 140, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_42 :
    pcp130_odBoxOk 2
      ⟨140, 141, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_43 :
    pcp130_odBoxOk 2
      ⟨141, 142, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_44 :
    pcp130_odBoxOk 2
      ⟨142, 143, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_45 :
    pcp130_odBoxOk 2
      ⟨143, 144, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_46 :
    pcp130_odBoxOk 2
      ⟨144, 145, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_47 :
    pcp130_odBoxOk 2
      ⟨145, 146, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_48 :
    pcp130_odBoxOk 2
      ⟨146, 147, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_49 :
    pcp130_odBoxOk 2
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_50 :
    pcp130_odBoxOk 2
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_51 :
    pcp130_odBoxOk 2
      ⟨149, 150, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_52 :
    pcp130_odBoxOk 2
      ⟨150, 151, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_53 :
    pcp130_odBoxOk 2
      ⟨151, 152, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_54 :
    pcp130_odBoxOk 2
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_55 :
    pcp130_odBoxOk 2
      ⟨153, 154, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_56 :
    pcp130_odBoxOk 2
      ⟨154, 155, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_57 :
    pcp130_odBoxOk 2
      ⟨155, 156, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_58 :
    pcp130_odBoxOk 2
      ⟨78, 79, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_59 :
    pcp130_odBoxOk 2
      ⟨79, 80, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_60 :
    pcp130_odBoxOk 2
      ⟨80, 81, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_61 :
    pcp130_odBoxOk 2
      ⟨81, 82, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_62 :
    pcp130_odBoxOk 2
      ⟨82, 83, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_63 :
    pcp130_odBoxOk 2
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_64 :
    pcp130_odBoxOk 2
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_65 :
    pcp130_odBoxOk 2
      ⟨85, 86, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_66 :
    pcp130_odBoxOk 2
      ⟨86, 87, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_67 :
    pcp130_odBoxOk 2
      ⟨87, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_68 :
    pcp130_odBoxOk 2
      ⟨89, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_69 :
    pcp130_odBoxOk 2
      ⟨91, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_70 :
    pcp130_odBoxOk 2
      ⟨93, 95, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_71 :
    pcp130_odBoxOk 2
      ⟨95, 97, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_72 :
    pcp130_odBoxOk 2
      ⟨97, 99, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_73 :
    pcp130_odBoxOk 2
      ⟨99, 101, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_74 :
    pcp130_odBoxOk 2
      ⟨101, 103, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_75 :
    pcp130_odBoxOk 2
      ⟨103, 105, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_76 :
    pcp130_odBoxOk 2
      ⟨105, 107, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_77 :
    pcp130_odBoxOk 2
      ⟨107, 109, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_78 :
    pcp130_odBoxOk 2
      ⟨109, 113, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_79 :
    pcp130_odBoxOk 2
      ⟨113, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_80 :
    pcp130_odBoxOk 2
      ⟨117, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_81 :
    pcp130_odBoxOk 2
      ⟨121, 125, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_82 :
    pcp130_odBoxOk 2
      ⟨125, 129, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_83 :
    pcp130_odBoxOk 2
      ⟨129, 133, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_84 :
    pcp130_odBoxOk 2
      ⟨133, 137, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_85 :
    pcp130_odBoxOk 2
      ⟨137, 141, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_86 :
    pcp130_odBoxOk 2
      ⟨141, 145, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_87 :
    pcp130_odBoxOk 2
      ⟨145, 149, 16, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_88 :
    pcp130_odBoxOk 2
      ⟨149, 153, 16, 39, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_89 :
    pcp130_odBoxOk 2
      ⟨153, 157, 16, 39, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_90 :
    pcp130_odBoxOk 2
      ⟨157, 161, 16, 39, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_91 :
    pcp130_odBoxOk 2
      ⟨161, 165, 16, 38, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_92 :
    pcp130_odBoxOk 2
      ⟨165, 169, 16, 38, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_93 :
    pcp130_odBoxOk 2
      ⟨169, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_94 :
    pcp130_odBoxOk 2
      ⟨177, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_95 :
    pcp130_odBoxOk 2
      ⟨185, 193, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_96 :
    pcp130_odBoxOk 2
      ⟨193, 201, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_97 :
    pcp130_odBoxOk 2
      ⟨201, 209, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_98 :
    pcp130_odBoxOk 2
      ⟨209, 217, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_99 :
    pcp130_odBoxOk 2
      ⟨217, 225, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_100 :
    pcp130_odBoxOk 2
      ⟨225, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_101 :
    pcp130_odBoxOk 2
      ⟨233, 241, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_102 :
    pcp130_odBoxOk 2
      ⟨241, 249, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_103 :
    pcp130_odBoxOk 2
      ⟨249, 265, 16, 33, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_104 :
    pcp130_odBoxOk 2
      ⟨265, 281, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_105 :
    pcp130_odBoxOk 2
      ⟨281, 297, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_106 :
    pcp130_odBoxOk 2
      ⟨297, 313, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_107 :
    pcp130_odBoxOk 2
      ⟨313, 329, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_108 :
    pcp130_odBoxOk 2
      ⟨329, 345, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_109 :
    pcp130_odBoxOk 2
      ⟨345, 361, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_110 :
    pcp130_odBoxOk 2
      ⟨361, 377, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_111 :
    pcp130_odBoxOk 2
      ⟨377, 409, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_112 :
    pcp130_odBoxOk 2
      ⟨409, 441, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_113 :
    pcp130_odBoxOk 2
      ⟨441, 473, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_114 :
    pcp130_odBoxOk 2
      ⟨473, 505, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_115 :
    pcp130_odBoxOk 2
      ⟨505, 537, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_116 :
    pcp130_odBoxOk 2
      ⟨537, 569, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_117 :
    pcp130_odBoxOk 2
      ⟨569, 601, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_118 :
    pcp130_odBoxOk 2
      ⟨601, 633, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_119 :
    pcp130_odBoxOk 2
      ⟨633, 697, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_120 :
    pcp130_odBoxOk 2
      ⟨697, 761, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od2_s0_121 :
    pcp130_odBoxOk 2
      ⟨761, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp130_od2_s0_boxes_c0 : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 12, 1, true⟩,
   ⟨51, 52, 16, 45, 13, 4, true⟩, ⟨104, 105, 32, 45, 12, 1, true⟩,
   ⟨105, 106, 32, 45, 12, 1, true⟩, ⟨106, 107, 32, 45, 13, 1, true⟩,
   ⟨107, 108, 32, 45, 14, 1, true⟩, ⟨108, 109, 32, 45, 14, 1, true⟩,
   ⟨109, 110, 32, 45, 14, 1, true⟩, ⟨110, 111, 32, 45, 13, 1, true⟩,
   ⟨111, 112, 32, 45, 13, 1, true⟩, ⟨224, 225, 64, 45, 11, 1, false⟩,
   ⟨225, 226, 64, 45, 11, 1, false⟩, ⟨226, 227, 64, 45, 11, 1, false⟩,
   ⟨227, 228, 64, 45, 11, 1, false⟩, ⟨114, 115, 32, 45, 13, 1, false⟩,
   ⟨115, 116, 32, 45, 12, 1, false⟩, ⟨116, 117, 32, 45, 12, 1, false⟩,
   ⟨117, 118, 32, 45, 11, 1, false⟩, ⟨118, 119, 32, 45, 11, 1, false⟩,
   ⟨119, 120, 32, 45, 11, 1, false⟩, ⟨120, 121, 32, 45, 11, 1, false⟩,
   ⟨121, 122, 32, 45, 11, 1, false⟩, ⟨122, 123, 32, 45, 11, 1, false⟩,
   ⟨123, 124, 32, 45, 11, 1, false⟩, ⟨124, 125, 32, 45, 11, 1, false⟩,
   ⟨125, 126, 32, 45, 10, 1, false⟩, ⟨126, 127, 32, 45, 10, 1, false⟩,
   ⟨127, 128, 32, 45, 10, 1, false⟩, ⟨128, 129, 32, 44, 10, 1, false⟩,
   ⟨129, 130, 32, 44, 11, 1, false⟩, ⟨130, 131, 32, 44, 11, 1, false⟩,
   ⟨131, 132, 32, 44, 11, 1, false⟩, ⟨132, 133, 32, 44, 11, 1, false⟩,
   ⟨133, 134, 32, 44, 11, 1, false⟩, ⟨134, 135, 32, 44, 11, 1, false⟩,
   ⟨135, 136, 32, 44, 11, 1, false⟩, ⟨136, 137, 32, 44, 11, 1, false⟩,
   ⟨137, 138, 32, 44, 11, 1, false⟩, ⟨138, 139, 32, 44, 11, 1, false⟩,
   ⟨139, 140, 32, 44, 11, 1, false⟩, ⟨140, 141, 32, 44, 12, 1, false⟩,
   ⟨141, 142, 32, 44, 12, 1, false⟩, ⟨142, 143, 32, 44, 13, 1, false⟩,
   ⟨143, 144, 32, 44, 13, 1, false⟩, ⟨144, 145, 32, 44, 13, 1, false⟩,
   ⟨145, 146, 32, 44, 13, 1, false⟩, ⟨146, 147, 32, 44, 13, 1, false⟩,
   ⟨147, 148, 32, 44, 12, 1, false⟩, ⟨148, 149, 32, 44, 12, 1, false⟩,
   ⟨149, 150, 32, 44, 11, 1, false⟩, ⟨150, 151, 32, 44, 11, 1, false⟩,
   ⟨151, 152, 32, 44, 11, 1, false⟩, ⟨152, 153, 32, 44, 11, 1, false⟩,
   ⟨153, 154, 32, 44, 10, 1, false⟩, ⟨154, 155, 32, 44, 10, 1, false⟩,
   ⟨155, 156, 32, 44, 10, 1, false⟩, ⟨78, 79, 16, 44, 11, 1, false⟩,
   ⟨79, 80, 16, 44, 11, 1, false⟩]
def pcp130_od2_s0_boxes_c1 : List OddFastBox :=
  [⟨80, 81, 16, 43, 10, 1, false⟩, ⟨81, 82, 16, 43, 9, 1, false⟩, ⟨82, 83, 16, 43, 9, 1, false⟩,
   ⟨83, 84, 16, 43, 9, 1, false⟩, ⟨84, 85, 16, 43, 9, 1, false⟩, ⟨85, 86, 16, 43, 8, 1, false⟩,
   ⟨86, 87, 16, 43, 8, 1, false⟩, ⟨87, 89, 16, 43, 10, 1, false⟩, ⟨89, 91, 16, 43, 9, 1, false⟩,
   ⟨91, 93, 16, 43, 9, 1, false⟩, ⟨93, 95, 16, 43, 8, 1, false⟩, ⟨95, 97, 16, 43, 8, 1, false⟩,
   ⟨97, 99, 16, 42, 7, 1, false⟩, ⟨99, 101, 16, 42, 7, 1, false⟩, ⟨101, 103, 16, 42, 7, 1, false⟩,
   ⟨103, 105, 16, 42, 7, 1, false⟩, ⟨105, 107, 16, 42, 7, 1, false⟩,
   ⟨107, 109, 16, 42, 7, 1, false⟩, ⟨109, 113, 16, 42, 9, 1, false⟩,
   ⟨113, 117, 16, 41, 8, 1, false⟩, ⟨117, 121, 16, 41, 7, 1, false⟩,
   ⟨121, 125, 16, 41, 7, 1, false⟩, ⟨125, 129, 16, 41, 7, 1, false⟩,
   ⟨129, 133, 16, 40, 6, 1, false⟩, ⟨133, 137, 16, 40, 6, 1, false⟩,
   ⟨137, 141, 16, 40, 6, 1, false⟩, ⟨141, 145, 16, 40, 6, 1, false⟩,
   ⟨145, 149, 16, 39, 5, 1, false⟩, ⟨149, 153, 16, 39, 7, 0, false⟩,
   ⟨153, 157, 16, 39, 7, 0, false⟩, ⟨157, 161, 16, 39, 6, 0, false⟩,
   ⟨161, 165, 16, 38, 6, 0, false⟩, ⟨165, 169, 16, 38, 5, 0, false⟩,
   ⟨169, 177, 16, 38, 7, 1, false⟩, ⟨177, 185, 16, 37, 7, 1, false⟩,
   ⟨185, 193, 16, 37, 7, 0, false⟩, ⟨193, 201, 16, 36, 6, 0, false⟩,
   ⟨201, 209, 16, 36, 5, 0, false⟩, ⟨209, 217, 16, 35, 5, 0, false⟩,
   ⟨217, 225, 16, 35, 5, 0, false⟩, ⟨225, 233, 16, 34, 5, 0, false⟩,
   ⟨233, 241, 16, 34, 5, 0, false⟩, ⟨241, 249, 16, 33, 4, 0, false⟩,
   ⟨249, 265, 16, 33, 8, 0, false⟩, ⟨265, 281, 16, 32, 6, 0, false⟩,
   ⟨281, 297, 16, 31, 5, 0, false⟩, ⟨297, 313, 16, 30, 5, 0, false⟩,
   ⟨313, 329, 16, 29, 5, 0, false⟩, ⟨329, 345, 16, 28, 4, 0, false⟩,
   ⟨345, 361, 16, 27, 4, 0, false⟩, ⟨361, 377, 16, 26, 4, 0, false⟩,
   ⟨377, 409, 16, 25, 6, 0, false⟩, ⟨409, 441, 16, 23, 5, 0, false⟩,
   ⟨441, 473, 16, 21, 5, 0, false⟩, ⟨473, 505, 16, 19, 5, 0, false⟩,
   ⟨505, 537, 16, 17, 4, 0, false⟩, ⟨537, 569, 16, 15, 4, 0, false⟩,
   ⟨569, 601, 16, 13, 4, 0, false⟩, ⟨601, 633, 16, 11, 4, 0, false⟩,
   ⟨633, 697, 16, 9, 6, 0, false⟩]
def pcp130_od2_s0_boxes_c2 : List OddFastBox :=
  [⟨697, 761, 16, 5, 5, 0, false⟩, ⟨761, 768, 16, 1, 1, 0, false⟩]
def pcp130_od2_s0_boxes : List OddFastBox :=
  pcp130_od2_s0_boxes_c0 ++ pcp130_od2_s0_boxes_c1 ++ pcp130_od2_s0_boxes_c2
private theorem pcp130_od2_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 2 48 1 768 16
      80 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 2 48 1 768 16
      48 16 (pcp130_od2_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_59 <|
  hr
private theorem pcp130_od2_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 2 48 1 768 16
      697 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 2 48 1 768 16
      80 16 (pcp130_od2_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_119 <|
  hr
private theorem pcp130_od2_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 2 48 1 768 16
      697 16 pcp130_od2_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od2_s0_121 <|
  checkOddSegFast_nil (by decide)
theorem pcp130_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 2 48 1 768 16
      48 16 pcp130_od2_s0_boxes = true :=
  pcp130_od2_s0_ok_s0 <|
  pcp130_od2_s0_ok_s1 <|
  pcp130_od2_s0_ok_last

theorem pcp130_od2_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 2
        48 16 768 16) :=
  pcp130_oddSeg 2 48 16 (by decide) 768 16 (by decide)
    pcp130_od2_s0_boxes rfl pcp130_od2_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
