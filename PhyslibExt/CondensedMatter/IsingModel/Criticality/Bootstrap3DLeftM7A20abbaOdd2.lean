/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20abbaCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.514625]x[1.21125,1.2125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_20abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_20abba_od2_0 :
    m7a_20abba_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_1 :
    m7a_20abba_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_2 :
    m7a_20abba_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_3 :
    m7a_20abba_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_4 :
    m7a_20abba_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_5 :
    m7a_20abba_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_6 :
    m7a_20abba_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_7 :
    m7a_20abba_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_8 :
    m7a_20abba_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_9 :
    m7a_20abba_odBoxOk 2
      ⟨217, 218, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_10 :
    m7a_20abba_odBoxOk 2
      ⟨218, 219, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_11 :
    m7a_20abba_odBoxOk 2
      ⟨219, 220, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_12 :
    m7a_20abba_odBoxOk 2
      ⟨220, 221, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_13 :
    m7a_20abba_odBoxOk 2
      ⟨221, 222, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_14 :
    m7a_20abba_odBoxOk 2
      ⟨222, 223, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_15 :
    m7a_20abba_odBoxOk 2
      ⟨223, 224, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_16 :
    m7a_20abba_odBoxOk 2
      ⟨448, 449, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_17 :
    m7a_20abba_odBoxOk 2
      ⟨449, 450, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_18 :
    m7a_20abba_odBoxOk 2
      ⟨225, 226, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_19 :
    m7a_20abba_odBoxOk 2
      ⟨226, 227, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_20 :
    m7a_20abba_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_21 :
    m7a_20abba_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_22 :
    m7a_20abba_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_23 :
    m7a_20abba_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_24 :
    m7a_20abba_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_25 :
    m7a_20abba_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_26 :
    m7a_20abba_odBoxOk 2
      ⟨233, 235, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_27 :
    m7a_20abba_odBoxOk 2
      ⟨235, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_28 :
    m7a_20abba_odBoxOk 2
      ⟨237, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_29 :
    m7a_20abba_odBoxOk 2
      ⟨239, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_30 :
    m7a_20abba_odBoxOk 2
      ⟨241, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_31 :
    m7a_20abba_odBoxOk 2
      ⟨243, 245, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_32 :
    m7a_20abba_odBoxOk 2
      ⟨245, 247, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_33 :
    m7a_20abba_odBoxOk 2
      ⟨247, 249, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_34 :
    m7a_20abba_odBoxOk 2
      ⟨249, 251, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_35 :
    m7a_20abba_odBoxOk 2
      ⟨251, 253, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_36 :
    m7a_20abba_odBoxOk 2
      ⟨253, 255, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_37 :
    m7a_20abba_odBoxOk 2
      ⟨255, 257, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_38 :
    m7a_20abba_odBoxOk 2
      ⟨257, 259, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_39 :
    m7a_20abba_odBoxOk 2
      ⟨259, 261, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_40 :
    m7a_20abba_odBoxOk 2
      ⟨261, 263, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_41 :
    m7a_20abba_odBoxOk 2
      ⟨263, 265, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_42 :
    m7a_20abba_odBoxOk 2
      ⟨265, 267, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_43 :
    m7a_20abba_odBoxOk 2
      ⟨267, 269, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_44 :
    m7a_20abba_odBoxOk 2
      ⟨269, 271, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_45 :
    m7a_20abba_odBoxOk 2
      ⟨271, 273, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_46 :
    m7a_20abba_odBoxOk 2
      ⟨273, 275, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_47 :
    m7a_20abba_odBoxOk 2
      ⟨275, 277, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_48 :
    m7a_20abba_odBoxOk 2
      ⟨277, 279, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_49 :
    m7a_20abba_odBoxOk 2
      ⟨279, 281, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_50 :
    m7a_20abba_odBoxOk 2
      ⟨281, 283, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_51 :
    m7a_20abba_odBoxOk 2
      ⟨283, 285, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_52 :
    m7a_20abba_odBoxOk 2
      ⟨285, 287, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_53 :
    m7a_20abba_odBoxOk 2
      ⟨287, 289, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_54 :
    m7a_20abba_odBoxOk 2
      ⟨289, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_55 :
    m7a_20abba_odBoxOk 2
      ⟨293, 297, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_56 :
    m7a_20abba_odBoxOk 2
      ⟨297, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_57 :
    m7a_20abba_odBoxOk 2
      ⟨301, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_58 :
    m7a_20abba_odBoxOk 2
      ⟨305, 309, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_59 :
    m7a_20abba_odBoxOk 2
      ⟨309, 313, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_60 :
    m7a_20abba_odBoxOk 2
      ⟨313, 317, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_61 :
    m7a_20abba_odBoxOk 2
      ⟨317, 321, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_62 :
    m7a_20abba_odBoxOk 2
      ⟨321, 325, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_63 :
    m7a_20abba_odBoxOk 2
      ⟨325, 329, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_64 :
    m7a_20abba_odBoxOk 2
      ⟨329, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_65 :
    m7a_20abba_odBoxOk 2
      ⟨337, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_66 :
    m7a_20abba_odBoxOk 2
      ⟨345, 353, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_67 :
    m7a_20abba_odBoxOk 2
      ⟨353, 361, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_68 :
    m7a_20abba_odBoxOk 2
      ⟨361, 369, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_69 :
    m7a_20abba_odBoxOk 2
      ⟨369, 377, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_70 :
    m7a_20abba_odBoxOk 2
      ⟨377, 385, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_71 :
    m7a_20abba_odBoxOk 2
      ⟨385, 393, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_72 :
    m7a_20abba_odBoxOk 2
      ⟨393, 401, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_73 :
    m7a_20abba_odBoxOk 2
      ⟨401, 409, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_74 :
    m7a_20abba_odBoxOk 2
      ⟨409, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_75 :
    m7a_20abba_odBoxOk 2
      ⟨425, 441, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_76 :
    m7a_20abba_odBoxOk 2
      ⟨441, 457, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_77 :
    m7a_20abba_odBoxOk 2
      ⟨457, 473, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_78 :
    m7a_20abba_odBoxOk 2
      ⟨473, 489, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_79 :
    m7a_20abba_odBoxOk 2
      ⟨489, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_80 :
    m7a_20abba_odBoxOk 2
      ⟨505, 521, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_81 :
    m7a_20abba_odBoxOk 2
      ⟨521, 537, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_82 :
    m7a_20abba_odBoxOk 2
      ⟨537, 553, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_83 :
    m7a_20abba_odBoxOk 2
      ⟨553, 569, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_84 :
    m7a_20abba_odBoxOk 2
      ⟨569, 585, 64, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_85 :
    m7a_20abba_odBoxOk 2
      ⟨585, 601, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_86 :
    m7a_20abba_odBoxOk 2
      ⟨601, 617, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_87 :
    m7a_20abba_odBoxOk 2
      ⟨617, 649, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_88 :
    m7a_20abba_odBoxOk 2
      ⟨649, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_89 :
    m7a_20abba_odBoxOk 2
      ⟨681, 713, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_90 :
    m7a_20abba_odBoxOk 2
      ⟨713, 745, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_91 :
    m7a_20abba_odBoxOk 2
      ⟨745, 777, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_92 :
    m7a_20abba_odBoxOk 2
      ⟨777, 809, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_93 :
    m7a_20abba_odBoxOk 2
      ⟨809, 841, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_94 :
    m7a_20abba_odBoxOk 2
      ⟨841, 873, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_95 :
    m7a_20abba_odBoxOk 2
      ⟨873, 905, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_96 :
    m7a_20abba_odBoxOk 2
      ⟨905, 937, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_97 :
    m7a_20abba_odBoxOk 2
      ⟨937, 969, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_98 :
    m7a_20abba_odBoxOk 2
      ⟨969, 1001, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_99 :
    m7a_20abba_odBoxOk 2
      ⟨1001, 1033, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_100 :
    m7a_20abba_odBoxOk 2
      ⟨1033, 1097, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_101 :
    m7a_20abba_odBoxOk 2
      ⟨1097, 1161, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_102 :
    m7a_20abba_odBoxOk 2
      ⟨1161, 1225, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_103 :
    m7a_20abba_odBoxOk 2
      ⟨1225, 1289, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_104 :
    m7a_20abba_odBoxOk 2
      ⟨1289, 1353, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_105 :
    m7a_20abba_odBoxOk 2
      ⟨1353, 1417, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_106 :
    m7a_20abba_odBoxOk 2
      ⟨1417, 1481, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_107 :
    m7a_20abba_odBoxOk 2
      ⟨1481, 1545, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_108 :
    m7a_20abba_odBoxOk 2
      ⟨1545, 1609, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_109 :
    m7a_20abba_odBoxOk 2
      ⟨1609, 1673, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_110 :
    m7a_20abba_odBoxOk 2
      ⟨1673, 1737, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_111 :
    m7a_20abba_odBoxOk 2
      ⟨1737, 1865, 64, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_112 :
    m7a_20abba_odBoxOk 2
      ⟨1865, 1993, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_113 :
    m7a_20abba_odBoxOk 2
      ⟨1993, 2121, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_114 :
    m7a_20abba_odBoxOk 2
      ⟨2121, 2249, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_115 :
    m7a_20abba_odBoxOk 2
      ⟨2249, 2377, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_116 :
    m7a_20abba_odBoxOk 2
      ⟨2377, 2505, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_117 :
    m7a_20abba_odBoxOk 2
      ⟨2505, 2633, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_118 :
    m7a_20abba_odBoxOk 2
      ⟨2633, 2761, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_119 :
    m7a_20abba_odBoxOk 2
      ⟨2761, 2889, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_120 :
    m7a_20abba_odBoxOk 2
      ⟨2889, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_20abba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_pPos m7a_20abba_pNeg m7a_20abba_pPosCol m7a_20abba_pNegCol
      4114 4117 9690 9700 8000 2
      48 1
      313 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_pPos m7a_20abba_pNeg m7a_20abba_pPosCol m7a_20abba_pNegCol
      4114 4117 9690 9700 8000 2
      48 1
      3 1 (m7a_20abba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_59 <|
  hr
private theorem m7a_20abba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_pPos m7a_20abba_pNeg m7a_20abba_pPosCol m7a_20abba_pNegCol
      4114 4117 9690 9700 8000 2
      48 1
      2889 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_pPos m7a_20abba_pNeg m7a_20abba_pPosCol m7a_20abba_pNegCol
      4114 4117 9690 9700 8000 2
      48 1
      313 64 (m7a_20abba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_119 <|
  hr
private theorem m7a_20abba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_pPos m7a_20abba_pNeg m7a_20abba_pPosCol m7a_20abba_pNegCol
      4114 4117 9690 9700 8000 2
      48 1
      2889 64 m7a_20abba_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_20abba_od2_120 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_20abba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_20abba_pPos m7a_20abba_pNeg m7a_20abba_pPosCol m7a_20abba_pNegCol
      4114 4117 9690 9700 8000 2
      48 1
      3 1 m7a_20abba_od2_boxes = true :=
  m7a_20abba_od2_ok_s0 <|
  m7a_20abba_od2_ok_s1 <|
  m7a_20abba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
