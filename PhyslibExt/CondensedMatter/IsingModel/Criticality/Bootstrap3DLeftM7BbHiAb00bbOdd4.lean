/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00bbCore

/-!
# Mixed Odd Chunk 4 for `[0.51275,0.5135]x[1.366875,1.36875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7bbhab_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhab_00bb_od4_0 :
    m7bbhab_00bb_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_1 :
    m7bbhab_00bb_odBoxOk 4
      ⟨81, 83, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_2 :
    m7bbhab_00bb_odBoxOk 4
      ⟨83, 85, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_3 :
    m7bbhab_00bb_odBoxOk 4
      ⟨85, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_4 :
    m7bbhab_00bb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_5 :
    m7bbhab_00bb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_6 :
    m7bbhab_00bb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_7 :
    m7bbhab_00bb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_8 :
    m7bbhab_00bb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_9 :
    m7bbhab_00bb_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_10 :
    m7bbhab_00bb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_11 :
    m7bbhab_00bb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_12 :
    m7bbhab_00bb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_13 :
    m7bbhab_00bb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_14 :
    m7bbhab_00bb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_15 :
    m7bbhab_00bb_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_16 :
    m7bbhab_00bb_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_17 :
    m7bbhab_00bb_odBoxOk 4
      ⟨193, 194, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_18 :
    m7bbhab_00bb_odBoxOk 4
      ⟨194, 195, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_19 :
    m7bbhab_00bb_odBoxOk 4
      ⟨195, 196, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_20 :
    m7bbhab_00bb_odBoxOk 4
      ⟨196, 197, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_21 :
    m7bbhab_00bb_odBoxOk 4
      ⟨197, 198, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_22 :
    m7bbhab_00bb_odBoxOk 4
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_23 :
    m7bbhab_00bb_odBoxOk 4
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_24 :
    m7bbhab_00bb_odBoxOk 4
      ⟨200, 201, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_25 :
    m7bbhab_00bb_odBoxOk 4
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_26 :
    m7bbhab_00bb_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_27 :
    m7bbhab_00bb_odBoxOk 4
      ⟨203, 205, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_28 :
    m7bbhab_00bb_odBoxOk 4
      ⟨205, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_29 :
    m7bbhab_00bb_odBoxOk 4
      ⟨207, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_30 :
    m7bbhab_00bb_odBoxOk 4
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_31 :
    m7bbhab_00bb_odBoxOk 4
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_32 :
    m7bbhab_00bb_odBoxOk 4
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_33 :
    m7bbhab_00bb_odBoxOk 4
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_34 :
    m7bbhab_00bb_odBoxOk 4
      ⟨217, 219, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_35 :
    m7bbhab_00bb_odBoxOk 4
      ⟨219, 221, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_36 :
    m7bbhab_00bb_odBoxOk 4
      ⟨221, 225, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_37 :
    m7bbhab_00bb_odBoxOk 4
      ⟨225, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_38 :
    m7bbhab_00bb_odBoxOk 4
      ⟨229, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_39 :
    m7bbhab_00bb_odBoxOk 4
      ⟨233, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_40 :
    m7bbhab_00bb_odBoxOk 4
      ⟨237, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_41 :
    m7bbhab_00bb_odBoxOk 4
      ⟨241, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_42 :
    m7bbhab_00bb_odBoxOk 4
      ⟨245, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_43 :
    m7bbhab_00bb_odBoxOk 4
      ⟨249, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_44 :
    m7bbhab_00bb_odBoxOk 4
      ⟨253, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_45 :
    m7bbhab_00bb_odBoxOk 4
      ⟨257, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_46 :
    m7bbhab_00bb_odBoxOk 4
      ⟨261, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_47 :
    m7bbhab_00bb_odBoxOk 4
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_48 :
    m7bbhab_00bb_odBoxOk 4
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_49 :
    m7bbhab_00bb_odBoxOk 4
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_50 :
    m7bbhab_00bb_odBoxOk 4
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_51 :
    m7bbhab_00bb_odBoxOk 4
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_52 :
    m7bbhab_00bb_odBoxOk 4
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_53 :
    m7bbhab_00bb_odBoxOk 4
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_54 :
    m7bbhab_00bb_odBoxOk 4
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_55 :
    m7bbhab_00bb_odBoxOk 4
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_56 :
    m7bbhab_00bb_odBoxOk 4
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_57 :
    m7bbhab_00bb_odBoxOk 4
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_58 :
    m7bbhab_00bb_odBoxOk 4
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_59 :
    m7bbhab_00bb_odBoxOk 4
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_60 :
    m7bbhab_00bb_odBoxOk 4
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_61 :
    m7bbhab_00bb_odBoxOk 4
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_62 :
    m7bbhab_00bb_odBoxOk 4
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_63 :
    m7bbhab_00bb_odBoxOk 4
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_64 :
    m7bbhab_00bb_odBoxOk 4
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_65 :
    m7bbhab_00bb_odBoxOk 4
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_66 :
    m7bbhab_00bb_odBoxOk 4
      ⟨341, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_67 :
    m7bbhab_00bb_odBoxOk 4
      ⟨345, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_68 :
    m7bbhab_00bb_odBoxOk 4
      ⟨349, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_69 :
    m7bbhab_00bb_odBoxOk 4
      ⟨353, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_70 :
    m7bbhab_00bb_odBoxOk 4
      ⟨357, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_71 :
    m7bbhab_00bb_odBoxOk 4
      ⟨361, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_72 :
    m7bbhab_00bb_odBoxOk 4
      ⟨365, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_73 :
    m7bbhab_00bb_odBoxOk 4
      ⟨369, 377, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_74 :
    m7bbhab_00bb_odBoxOk 4
      ⟨377, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_75 :
    m7bbhab_00bb_odBoxOk 4
      ⟨385, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_76 :
    m7bbhab_00bb_odBoxOk 4
      ⟨393, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_77 :
    m7bbhab_00bb_odBoxOk 4
      ⟨401, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_78 :
    m7bbhab_00bb_odBoxOk 4
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_79 :
    m7bbhab_00bb_odBoxOk 4
      ⟨417, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_80 :
    m7bbhab_00bb_odBoxOk 4
      ⟨425, 433, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_81 :
    m7bbhab_00bb_odBoxOk 4
      ⟨433, 441, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_82 :
    m7bbhab_00bb_odBoxOk 4
      ⟨441, 449, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_83 :
    m7bbhab_00bb_odBoxOk 4
      ⟨449, 465, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_84 :
    m7bbhab_00bb_odBoxOk 4
      ⟨465, 481, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_85 :
    m7bbhab_00bb_odBoxOk 4
      ⟨481, 497, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_86 :
    m7bbhab_00bb_odBoxOk 4
      ⟨497, 513, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_87 :
    m7bbhab_00bb_odBoxOk 4
      ⟨513, 529, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_88 :
    m7bbhab_00bb_odBoxOk 4
      ⟨529, 545, 32, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_89 :
    m7bbhab_00bb_odBoxOk 4
      ⟨545, 561, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_90 :
    m7bbhab_00bb_odBoxOk 4
      ⟨561, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_91 :
    m7bbhab_00bb_odBoxOk 4
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_92 :
    m7bbhab_00bb_odBoxOk 4
      ⟨593, 625, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_93 :
    m7bbhab_00bb_odBoxOk 4
      ⟨625, 657, 32, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_94 :
    m7bbhab_00bb_odBoxOk 4
      ⟨657, 689, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_95 :
    m7bbhab_00bb_odBoxOk 4
      ⟨689, 721, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_96 :
    m7bbhab_00bb_odBoxOk 4
      ⟨721, 753, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_97 :
    m7bbhab_00bb_odBoxOk 4
      ⟨753, 785, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_98 :
    m7bbhab_00bb_odBoxOk 4
      ⟨785, 817, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_99 :
    m7bbhab_00bb_odBoxOk 4
      ⟨817, 849, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_100 :
    m7bbhab_00bb_odBoxOk 4
      ⟨849, 881, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_101 :
    m7bbhab_00bb_odBoxOk 4
      ⟨881, 945, 32, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_102 :
    m7bbhab_00bb_odBoxOk 4
      ⟨945, 1009, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_103 :
    m7bbhab_00bb_odBoxOk 4
      ⟨1009, 1073, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_104 :
    m7bbhab_00bb_odBoxOk 4
      ⟨1073, 1137, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_105 :
    m7bbhab_00bb_odBoxOk 4
      ⟨1137, 1201, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_106 :
    m7bbhab_00bb_odBoxOk 4
      ⟨1201, 1265, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_107 :
    m7bbhab_00bb_odBoxOk 4
      ⟨1265, 1329, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_108 :
    m7bbhab_00bb_odBoxOk 4
      ⟨1329, 1393, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_109 :
    m7bbhab_00bb_odBoxOk 4
      ⟨1393, 1457, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_110 :
    m7bbhab_00bb_odBoxOk 4
      ⟨1457, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_pPos m7bbhab_00bb_pNeg m7bbhab_00bb_pPosCol m7bbhab_00bb_pNegCol
      4102 4108 10935 10950 8000 4
      48 1
      317 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_pPos m7bbhab_00bb_pNeg m7bbhab_00bb_pPosCol m7bbhab_00bb_pNegCol
      4102 4108 10935 10950 8000 4
      48 1
      5 1 (m7bbhab_00bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_59 <|
  hr
private theorem m7bbhab_00bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_pPos m7bbhab_00bb_pNeg m7bbhab_00bb_pPosCol m7bbhab_00bb_pNegCol
      4102 4108 10935 10950 8000 4
      48 1
      317 32 m7bbhab_00bb_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00bb_od4_110 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbhab_00bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00bb_pPos m7bbhab_00bb_pNeg m7bbhab_00bb_pPosCol m7bbhab_00bb_pNegCol
      4102 4108 10935 10950 8000 4
      48 1
      5 1 m7bbhab_00bb_od4_boxes = true :=
  m7bbhab_00bb_od4_ok_s0 <|
  m7bbhab_00bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
