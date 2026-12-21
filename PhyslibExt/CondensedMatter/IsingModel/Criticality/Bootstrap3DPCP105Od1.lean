/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP105Core

/-!
# Parent Odd Continuum Chunk 1 for `[103/200,517/1000]x[123/100,31/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp105_od1_s0_0 :
    pcp105_odBoxOk 1
      ⟨149, 150, 64, 46, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_1 :
    pcp105_odBoxOk 1
      ⟨75, 76, 32, 46, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_2 :
    pcp105_odBoxOk 1
      ⟨76, 77, 32, 46, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_3 :
    pcp105_odBoxOk 1
      ⟨77, 78, 32, 46, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_4 :
    pcp105_odBoxOk 1
      ⟨78, 79, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_5 :
    pcp105_odBoxOk 1
      ⟨79, 81, 32, 46, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_6 :
    pcp105_odBoxOk 1
      ⟨81, 82, 32, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_7 :
    pcp105_odBoxOk 1
      ⟨82, 83, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_8 :
    pcp105_odBoxOk 1
      ⟨83, 84, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_9 :
    pcp105_odBoxOk 1
      ⟨84, 85, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_10 :
    pcp105_odBoxOk 1
      ⟨85, 86, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_11 :
    pcp105_odBoxOk 1
      ⟨86, 87, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_12 :
    pcp105_odBoxOk 1
      ⟨87, 89, 32, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_13 :
    pcp105_odBoxOk 1
      ⟨89, 91, 32, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_14 :
    pcp105_odBoxOk 1
      ⟨91, 93, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_15 :
    pcp105_odBoxOk 1
      ⟨93, 95, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_16 :
    pcp105_odBoxOk 1
      ⟨95, 97, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_17 :
    pcp105_odBoxOk 1
      ⟨97, 99, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_18 :
    pcp105_odBoxOk 1
      ⟨99, 101, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_19 :
    pcp105_odBoxOk 1
      ⟨101, 103, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_20 :
    pcp105_odBoxOk 1
      ⟨103, 105, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_21 :
    pcp105_odBoxOk 1
      ⟨105, 107, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_22 :
    pcp105_odBoxOk 1
      ⟨107, 109, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_23 :
    pcp105_odBoxOk 1
      ⟨109, 111, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_24 :
    pcp105_odBoxOk 1
      ⟨111, 115, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_25 :
    pcp105_odBoxOk 1
      ⟨115, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_26 :
    pcp105_odBoxOk 1
      ⟨119, 123, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_27 :
    pcp105_odBoxOk 1
      ⟨123, 127, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_28 :
    pcp105_odBoxOk 1
      ⟨127, 131, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_29 :
    pcp105_odBoxOk 1
      ⟨131, 135, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_30 :
    pcp105_odBoxOk 1
      ⟨135, 139, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_31 :
    pcp105_odBoxOk 1
      ⟨139, 143, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_32 :
    pcp105_odBoxOk 1
      ⟨143, 147, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_33 :
    pcp105_odBoxOk 1
      ⟨147, 151, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_34 :
    pcp105_odBoxOk 1
      ⟨151, 155, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_35 :
    pcp105_odBoxOk 1
      ⟨155, 159, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_36 :
    pcp105_odBoxOk 1
      ⟨159, 163, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_37 :
    pcp105_odBoxOk 1
      ⟨163, 167, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_38 :
    pcp105_odBoxOk 1
      ⟨167, 171, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_39 :
    pcp105_odBoxOk 1
      ⟨171, 175, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_40 :
    pcp105_odBoxOk 1
      ⟨175, 179, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_41 :
    pcp105_odBoxOk 1
      ⟨179, 183, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_42 :
    pcp105_odBoxOk 1
      ⟨183, 187, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_43 :
    pcp105_odBoxOk 1
      ⟨187, 191, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_44 :
    pcp105_odBoxOk 1
      ⟨191, 195, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_45 :
    pcp105_odBoxOk 1
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_46 :
    pcp105_odBoxOk 1
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_47 :
    pcp105_odBoxOk 1
      ⟨203, 207, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_48 :
    pcp105_odBoxOk 1
      ⟨207, 211, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_49 :
    pcp105_odBoxOk 1
      ⟨211, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_50 :
    pcp105_odBoxOk 1
      ⟨215, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_51 :
    pcp105_odBoxOk 1
      ⟨219, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_52 :
    pcp105_odBoxOk 1
      ⟨223, 227, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_53 :
    pcp105_odBoxOk 1
      ⟨227, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_54 :
    pcp105_odBoxOk 1
      ⟨231, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_55 :
    pcp105_odBoxOk 1
      ⟨235, 237, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_56 :
    pcp105_odBoxOk 1
      ⟨237, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_57 :
    pcp105_odBoxOk 1
      ⟨239, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_58 :
    pcp105_odBoxOk 1
      ⟨241, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_59 :
    pcp105_odBoxOk 1
      ⟨243, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_60 :
    pcp105_odBoxOk 1
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_61 :
    pcp105_odBoxOk 1
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_62 :
    pcp105_odBoxOk 1
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_63 :
    pcp105_odBoxOk 1
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_64 :
    pcp105_odBoxOk 1
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_65 :
    pcp105_odBoxOk 1
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_66 :
    pcp105_odBoxOk 1
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_67 :
    pcp105_odBoxOk 1
      ⟨259, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_68 :
    pcp105_odBoxOk 1
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_69 :
    pcp105_odBoxOk 1
      ⟨263, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_70 :
    pcp105_odBoxOk 1
      ⟨265, 269, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_71 :
    pcp105_odBoxOk 1
      ⟨269, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_72 :
    pcp105_odBoxOk 1
      ⟨273, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_73 :
    pcp105_odBoxOk 1
      ⟨277, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_74 :
    pcp105_odBoxOk 1
      ⟨281, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_75 :
    pcp105_odBoxOk 1
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_76 :
    pcp105_odBoxOk 1
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_77 :
    pcp105_odBoxOk 1
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_78 :
    pcp105_odBoxOk 1
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_79 :
    pcp105_odBoxOk 1
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_80 :
    pcp105_odBoxOk 1
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_81 :
    pcp105_odBoxOk 1
      ⟨309, 313, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_82 :
    pcp105_odBoxOk 1
      ⟨313, 317, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_83 :
    pcp105_odBoxOk 1
      ⟨317, 321, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_84 :
    pcp105_odBoxOk 1
      ⟨321, 329, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_85 :
    pcp105_odBoxOk 1
      ⟨329, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_86 :
    pcp105_odBoxOk 1
      ⟨337, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_87 :
    pcp105_odBoxOk 1
      ⟨345, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_88 :
    pcp105_odBoxOk 1
      ⟨353, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_89 :
    pcp105_odBoxOk 1
      ⟨361, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_90 :
    pcp105_odBoxOk 1
      ⟨369, 377, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_91 :
    pcp105_odBoxOk 1
      ⟨377, 385, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_92 :
    pcp105_odBoxOk 1
      ⟨385, 393, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_93 :
    pcp105_odBoxOk 1
      ⟨393, 401, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_94 :
    pcp105_odBoxOk 1
      ⟨401, 409, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_95 :
    pcp105_odBoxOk 1
      ⟨409, 417, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_96 :
    pcp105_odBoxOk 1
      ⟨417, 425, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_97 :
    pcp105_odBoxOk 1
      ⟨425, 441, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_98 :
    pcp105_odBoxOk 1
      ⟨441, 457, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_99 :
    pcp105_odBoxOk 1
      ⟨457, 473, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_100 :
    pcp105_odBoxOk 1
      ⟨473, 489, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_101 :
    pcp105_odBoxOk 1
      ⟨489, 505, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_102 :
    pcp105_odBoxOk 1
      ⟨505, 521, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_103 :
    pcp105_odBoxOk 1
      ⟨521, 537, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_104 :
    pcp105_odBoxOk 1
      ⟨537, 553, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_105 :
    pcp105_odBoxOk 1
      ⟨553, 569, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_106 :
    pcp105_odBoxOk 1
      ⟨569, 585, 32, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_107 :
    pcp105_odBoxOk 1
      ⟨585, 601, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_108 :
    pcp105_odBoxOk 1
      ⟨601, 617, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_109 :
    pcp105_odBoxOk 1
      ⟨617, 633, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_110 :
    pcp105_odBoxOk 1
      ⟨633, 649, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_111 :
    pcp105_odBoxOk 1
      ⟨649, 681, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_112 :
    pcp105_odBoxOk 1
      ⟨681, 713, 32, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_113 :
    pcp105_odBoxOk 1
      ⟨713, 745, 32, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_114 :
    pcp105_odBoxOk 1
      ⟨745, 777, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_115 :
    pcp105_odBoxOk 1
      ⟨777, 809, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_116 :
    pcp105_odBoxOk 1
      ⟨809, 841, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_117 :
    pcp105_odBoxOk 1
      ⟨841, 873, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_118 :
    pcp105_odBoxOk 1
      ⟨873, 905, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_119 :
    pcp105_odBoxOk 1
      ⟨905, 937, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_120 :
    pcp105_odBoxOk 1
      ⟨937, 969, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_121 :
    pcp105_odBoxOk 1
      ⟨969, 1001, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_122 :
    pcp105_odBoxOk 1
      ⟨1001, 1033, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_123 :
    pcp105_odBoxOk 1
      ⟨1033, 1065, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_124 :
    pcp105_odBoxOk 1
      ⟨1065, 1097, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_125 :
    pcp105_odBoxOk 1
      ⟨1097, 1161, 32, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_126 :
    pcp105_odBoxOk 1
      ⟨1161, 1225, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_127 :
    pcp105_odBoxOk 1
      ⟨1225, 1289, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_128 :
    pcp105_odBoxOk 1
      ⟨1289, 1353, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_129 :
    pcp105_odBoxOk 1
      ⟨1353, 1417, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_130 :
    pcp105_odBoxOk 1
      ⟨2834, 2953, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp105_od1_s0_131 :
    pcp105_odBoxOk 1
      ⟨2953, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp105_od1_s0_boxes_c0 : List OddFastBox :=
  [⟨149, 150, 64, 46, 14, 5, true⟩, ⟨75, 76, 32, 46, 14, 5, true⟩, ⟨76, 77, 32, 46, 14, 4, true⟩,
   ⟨77, 78, 32, 46, 14, 1, true⟩, ⟨78, 79, 32, 46, 13, 1, true⟩, ⟨79, 81, 32, 46, 14, 5, true⟩,
   ⟨81, 82, 32, 46, 12, 1, false⟩, ⟨82, 83, 32, 46, 11, 1, false⟩, ⟨83, 84, 32, 46, 11, 1, false⟩,
   ⟨84, 85, 32, 46, 11, 1, false⟩, ⟨85, 86, 32, 46, 11, 1, false⟩, ⟨86, 87, 32, 46, 11, 1, false⟩,
   ⟨87, 89, 32, 46, 13, 1, false⟩, ⟨89, 91, 32, 46, 12, 1, false⟩, ⟨91, 93, 32, 46, 11, 1, false⟩,
   ⟨93, 95, 32, 46, 11, 1, false⟩, ⟨95, 97, 32, 46, 10, 1, false⟩, ⟨97, 99, 32, 45, 10, 1, false⟩,
   ⟨99, 101, 32, 45, 10, 1, false⟩, ⟨101, 103, 32, 45, 10, 1, false⟩,
   ⟨103, 105, 32, 45, 10, 1, false⟩, ⟨105, 107, 32, 45, 9, 1, false⟩,
   ⟨107, 109, 32, 45, 9, 1, false⟩, ⟨109, 111, 32, 45, 9, 1, false⟩,
   ⟨111, 115, 32, 45, 12, 1, false⟩, ⟨115, 119, 32, 45, 11, 1, false⟩,
   ⟨119, 123, 32, 45, 10, 1, false⟩, ⟨123, 127, 32, 45, 10, 1, false⟩,
   ⟨127, 131, 32, 45, 9, 1, false⟩, ⟨131, 135, 32, 44, 9, 1, false⟩,
   ⟨135, 139, 32, 44, 9, 1, false⟩, ⟨139, 143, 32, 44, 9, 1, false⟩,
   ⟨143, 147, 32, 44, 9, 1, false⟩, ⟨147, 151, 32, 44, 9, 1, false⟩,
   ⟨151, 155, 32, 44, 9, 1, false⟩, ⟨155, 159, 32, 44, 9, 1, false⟩,
   ⟨159, 163, 32, 44, 8, 1, false⟩, ⟨163, 167, 32, 43, 8, 1, false⟩,
   ⟨167, 171, 32, 43, 8, 1, false⟩, ⟨171, 175, 32, 43, 8, 1, false⟩,
   ⟨175, 179, 32, 43, 8, 1, false⟩, ⟨179, 183, 32, 43, 8, 1, false⟩,
   ⟨183, 187, 32, 43, 8, 1, false⟩, ⟨187, 191, 32, 43, 8, 1, false⟩,
   ⟨191, 195, 32, 43, 8, 1, false⟩, ⟨195, 199, 32, 42, 8, 1, false⟩,
   ⟨199, 203, 32, 42, 8, 1, false⟩, ⟨203, 207, 32, 42, 8, 1, false⟩,
   ⟨207, 211, 32, 42, 8, 1, false⟩, ⟨211, 215, 32, 42, 9, 1, false⟩,
   ⟨215, 219, 32, 42, 9, 1, false⟩, ⟨219, 223, 32, 42, 9, 1, false⟩,
   ⟨223, 227, 32, 42, 9, 1, false⟩, ⟨227, 231, 32, 41, 9, 1, false⟩,
   ⟨231, 235, 32, 41, 10, 1, false⟩, ⟨235, 237, 32, 41, 8, 1, false⟩,
   ⟨237, 239, 32, 41, 8, 1, false⟩, ⟨239, 241, 32, 41, 8, 1, false⟩,
   ⟨241, 243, 32, 41, 8, 1, false⟩, ⟨243, 245, 32, 41, 8, 1, false⟩]
def pcp105_od1_s0_boxes_c1 : List OddFastBox :=
  [⟨245, 247, 32, 41, 8, 1, false⟩, ⟨247, 249, 32, 41, 8, 1, false⟩,
   ⟨249, 251, 32, 41, 8, 1, false⟩, ⟨251, 253, 32, 41, 8, 1, false⟩,
   ⟨253, 255, 32, 41, 8, 1, false⟩, ⟨255, 257, 32, 41, 8, 1, false⟩,
   ⟨257, 259, 32, 40, 8, 1, false⟩, ⟨259, 261, 32, 40, 8, 1, false⟩,
   ⟨261, 263, 32, 40, 8, 1, false⟩, ⟨263, 265, 32, 40, 7, 1, false⟩,
   ⟨265, 269, 32, 40, 10, 1, false⟩, ⟨269, 273, 32, 40, 9, 1, false⟩,
   ⟨273, 277, 32, 40, 9, 1, false⟩, ⟨277, 281, 32, 40, 8, 1, false⟩,
   ⟨281, 285, 32, 40, 8, 1, false⟩, ⟨285, 289, 32, 40, 7, 1, false⟩,
   ⟨289, 293, 32, 39, 7, 1, false⟩, ⟨293, 297, 32, 39, 7, 1, false⟩,
   ⟨297, 301, 32, 39, 7, 1, false⟩, ⟨301, 305, 32, 39, 7, 1, false⟩,
   ⟨305, 309, 32, 39, 7, 1, false⟩, ⟨309, 313, 32, 39, 6, 1, false⟩,
   ⟨313, 317, 32, 39, 6, 1, false⟩, ⟨317, 321, 32, 39, 6, 1, false⟩,
   ⟨321, 329, 32, 38, 8, 1, false⟩, ⟨329, 337, 32, 38, 7, 1, false⟩,
   ⟨337, 345, 32, 38, 7, 1, false⟩, ⟨345, 353, 32, 38, 6, 1, false⟩,
   ⟨353, 361, 32, 37, 6, 1, false⟩, ⟨361, 369, 32, 37, 6, 1, false⟩,
   ⟨369, 377, 32, 37, 5, 1, false⟩, ⟨377, 385, 32, 37, 5, 1, false⟩,
   ⟨385, 393, 32, 36, 5, 1, false⟩, ⟨393, 401, 32, 36, 5, 1, false⟩,
   ⟨401, 409, 32, 36, 5, 1, false⟩, ⟨409, 417, 32, 36, 5, 1, false⟩,
   ⟨417, 425, 32, 35, 5, 1, false⟩, ⟨425, 441, 32, 35, 8, 1, false⟩,
   ⟨441, 457, 32, 35, 6, 1, false⟩, ⟨457, 473, 32, 34, 6, 1, false⟩,
   ⟨473, 489, 32, 34, 5, 1, false⟩, ⟨489, 505, 32, 33, 5, 1, false⟩,
   ⟨505, 521, 32, 33, 5, 1, false⟩, ⟨521, 537, 32, 32, 5, 1, false⟩,
   ⟨537, 553, 32, 32, 5, 1, false⟩, ⟨553, 569, 32, 31, 5, 1, false⟩,
   ⟨569, 585, 32, 31, 4, 1, false⟩, ⟨585, 601, 32, 30, 6, 0, false⟩,
   ⟨601, 617, 32, 30, 5, 0, false⟩, ⟨617, 633, 32, 29, 5, 0, false⟩,
   ⟨633, 649, 32, 29, 5, 0, false⟩, ⟨649, 681, 32, 28, 7, 1, false⟩,
   ⟨681, 713, 32, 27, 6, 1, false⟩, ⟨713, 745, 32, 26, 5, 1, false⟩,
   ⟨745, 777, 32, 25, 6, 0, false⟩, ⟨777, 809, 32, 24, 5, 0, false⟩,
   ⟨809, 841, 32, 23, 5, 0, false⟩, ⟨841, 873, 32, 22, 5, 0, false⟩,
   ⟨873, 905, 32, 21, 5, 0, false⟩, ⟨905, 937, 32, 20, 4, 0, false⟩]
def pcp105_od1_s0_boxes_c2 : List OddFastBox :=
  [⟨937, 969, 32, 19, 4, 0, false⟩, ⟨969, 1001, 32, 18, 4, 0, false⟩,
   ⟨1001, 1033, 32, 17, 4, 0, false⟩, ⟨1033, 1065, 32, 16, 4, 0, false⟩,
   ⟨1065, 1097, 32, 15, 4, 0, false⟩, ⟨1097, 1161, 32, 14, 6, 1, false⟩,
   ⟨1161, 1225, 32, 12, 6, 0, false⟩, ⟨1225, 1289, 32, 10, 5, 0, false⟩,
   ⟨1289, 1353, 32, 8, 5, 0, false⟩, ⟨1353, 1417, 32, 6, 5, 0, false⟩,
   ⟨2834, 2953, 64, 4, 3, 0, false⟩, ⟨2953, 3072, 64, 2, 2, 0, false⟩]
def pcp105_od1_s0_boxes : List OddFastBox :=
  pcp105_od1_s0_boxes_c0 ++ pcp105_od1_s0_boxes_c1 ++ pcp105_od1_s0_boxes_c2
private theorem pcp105_od1_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 1 48 1 3072 64
      245 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 1 48 1 3072 64
      149 64 (pcp105_od1_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_59 <|
  hr
private theorem pcp105_od1_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 1 48 1 3072 64
      937 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 1 48 1 3072 64
      245 32 (pcp105_od1_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_119 <|
  hr
private theorem pcp105_od1_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 1 48 1 3072 64
      937 32 pcp105_od1_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp105_od1_s0_131 <|
  checkOddSegFast_nil (by decide)
theorem pcp105_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp105_pPos pcp105_pNeg pcp105_pPosCol pcp105_pNegCol
      515 517 1230 1240 1000 1 48 1 3072 64
      149 64 pcp105_od1_s0_boxes = true :=
  pcp105_od1_s0_ok_s0 <|
  pcp105_od1_s0_ok_s1 <|
  pcp105_od1_s0_ok_last

theorem pcp105_od1_s0 :
    OnRect 515 517 1230 1240 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp105_alpha 48 1 1
        149 64 3072 64) :=
  pcp105_oddSeg 1 149 64 (by decide) 3072 64 (by decide)
    pcp105_od1_s0_boxes rfl pcp105_od1_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
