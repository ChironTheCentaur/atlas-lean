/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbabbCore

/-!
# Mixed Odd Chunk 8 for `[0.51525,0.5155]x[1.359375,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m8b_15bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_15bbabb_od8_0 :
    m8b_15bbabb_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_1 :
    m8b_15bbabb_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_2 :
    m8b_15bbabb_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_3 :
    m8b_15bbabb_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_4 :
    m8b_15bbabb_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_5 :
    m8b_15bbabb_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_6 :
    m8b_15bbabb_odBoxOk 8
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_7 :
    m8b_15bbabb_odBoxOk 8
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_8 :
    m8b_15bbabb_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_9 :
    m8b_15bbabb_odBoxOk 8
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_10 :
    m8b_15bbabb_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_11 :
    m8b_15bbabb_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_12 :
    m8b_15bbabb_odBoxOk 8
      ⟨318, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_13 :
    m8b_15bbabb_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_14 :
    m8b_15bbabb_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_15 :
    m8b_15bbabb_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_16 :
    m8b_15bbabb_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_17 :
    m8b_15bbabb_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_18 :
    m8b_15bbabb_odBoxOk 8
      ⟨648, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_19 :
    m8b_15bbabb_odBoxOk 8
      ⟨649, 650, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_20 :
    m8b_15bbabb_odBoxOk 8
      ⟨650, 651, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_21 :
    m8b_15bbabb_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_22 :
    m8b_15bbabb_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_23 :
    m8b_15bbabb_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_24 :
    m8b_15bbabb_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_25 :
    m8b_15bbabb_odBoxOk 8
      ⟨655, 656, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_26 :
    m8b_15bbabb_odBoxOk 8
      ⟨656, 657, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_27 :
    m8b_15bbabb_odBoxOk 8
      ⟨657, 658, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_28 :
    m8b_15bbabb_odBoxOk 8
      ⟨329, 330, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_29 :
    m8b_15bbabb_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_30 :
    m8b_15bbabb_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_31 :
    m8b_15bbabb_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_32 :
    m8b_15bbabb_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_33 :
    m8b_15bbabb_odBoxOk 8
      ⟨334, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_34 :
    m8b_15bbabb_odBoxOk 8
      ⟨335, 336, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_35 :
    m8b_15bbabb_odBoxOk 8
      ⟨168, 169, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_36 :
    m8b_15bbabb_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_37 :
    m8b_15bbabb_odBoxOk 8
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_38 :
    m8b_15bbabb_odBoxOk 8
      ⟨171, 172, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_39 :
    m8b_15bbabb_odBoxOk 8
      ⟨172, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_40 :
    m8b_15bbabb_odBoxOk 8
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_41 :
    m8b_15bbabb_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_42 :
    m8b_15bbabb_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_43 :
    m8b_15bbabb_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_44 :
    m8b_15bbabb_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_45 :
    m8b_15bbabb_odBoxOk 8
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_46 :
    m8b_15bbabb_odBoxOk 8
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_47 :
    m8b_15bbabb_odBoxOk 8
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_48 :
    m8b_15bbabb_odBoxOk 8
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_49 :
    m8b_15bbabb_odBoxOk 8
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_50 :
    m8b_15bbabb_odBoxOk 8
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_51 :
    m8b_15bbabb_odBoxOk 8
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_52 :
    m8b_15bbabb_odBoxOk 8
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_53 :
    m8b_15bbabb_odBoxOk 8
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_54 :
    m8b_15bbabb_odBoxOk 8
      ⟨195, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_55 :
    m8b_15bbabb_odBoxOk 8
      ⟨197, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_56 :
    m8b_15bbabb_odBoxOk 8
      ⟨199, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_57 :
    m8b_15bbabb_odBoxOk 8
      ⟨201, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_58 :
    m8b_15bbabb_odBoxOk 8
      ⟨203, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_59 :
    m8b_15bbabb_odBoxOk 8
      ⟨205, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_60 :
    m8b_15bbabb_odBoxOk 8
      ⟨207, 209, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_61 :
    m8b_15bbabb_odBoxOk 8
      ⟨209, 211, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_62 :
    m8b_15bbabb_odBoxOk 8
      ⟨211, 213, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_63 :
    m8b_15bbabb_odBoxOk 8
      ⟨213, 215, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_64 :
    m8b_15bbabb_odBoxOk 8
      ⟨215, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_65 :
    m8b_15bbabb_odBoxOk 8
      ⟨217, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_66 :
    m8b_15bbabb_odBoxOk 8
      ⟨219, 221, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_67 :
    m8b_15bbabb_odBoxOk 8
      ⟨221, 225, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_68 :
    m8b_15bbabb_odBoxOk 8
      ⟨225, 229, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_69 :
    m8b_15bbabb_odBoxOk 8
      ⟨229, 233, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_70 :
    m8b_15bbabb_odBoxOk 8
      ⟨233, 237, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_71 :
    m8b_15bbabb_odBoxOk 8
      ⟨237, 241, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_72 :
    m8b_15bbabb_odBoxOk 8
      ⟨241, 245, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_73 :
    m8b_15bbabb_odBoxOk 8
      ⟨245, 249, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_74 :
    m8b_15bbabb_odBoxOk 8
      ⟨249, 253, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_75 :
    m8b_15bbabb_odBoxOk 8
      ⟨253, 257, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_76 :
    m8b_15bbabb_odBoxOk 8
      ⟨257, 261, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_77 :
    m8b_15bbabb_odBoxOk 8
      ⟨261, 265, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_78 :
    m8b_15bbabb_odBoxOk 8
      ⟨265, 269, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_79 :
    m8b_15bbabb_odBoxOk 8
      ⟨269, 273, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_80 :
    m8b_15bbabb_odBoxOk 8
      ⟨273, 277, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_81 :
    m8b_15bbabb_odBoxOk 8
      ⟨277, 281, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_82 :
    m8b_15bbabb_odBoxOk 8
      ⟨281, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_83 :
    m8b_15bbabb_odBoxOk 8
      ⟨285, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_84 :
    m8b_15bbabb_odBoxOk 8
      ⟨289, 293, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_85 :
    m8b_15bbabb_odBoxOk 8
      ⟨293, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_86 :
    m8b_15bbabb_odBoxOk 8
      ⟨297, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_87 :
    m8b_15bbabb_odBoxOk 8
      ⟨301, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_88 :
    m8b_15bbabb_odBoxOk 8
      ⟨305, 313, 16, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_89 :
    m8b_15bbabb_odBoxOk 8
      ⟨313, 321, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_90 :
    m8b_15bbabb_odBoxOk 8
      ⟨321, 329, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_91 :
    m8b_15bbabb_odBoxOk 8
      ⟨329, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_92 :
    m8b_15bbabb_odBoxOk 8
      ⟨337, 345, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_93 :
    m8b_15bbabb_odBoxOk 8
      ⟨345, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_94 :
    m8b_15bbabb_odBoxOk 8
      ⟨353, 361, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_95 :
    m8b_15bbabb_odBoxOk 8
      ⟨361, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_96 :
    m8b_15bbabb_odBoxOk 8
      ⟨369, 377, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_97 :
    m8b_15bbabb_odBoxOk 8
      ⟨377, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_98 :
    m8b_15bbabb_odBoxOk 8
      ⟨385, 393, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_99 :
    m8b_15bbabb_odBoxOk 8
      ⟨393, 401, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_100 :
    m8b_15bbabb_odBoxOk 8
      ⟨401, 409, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_101 :
    m8b_15bbabb_odBoxOk 8
      ⟨409, 417, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_102 :
    m8b_15bbabb_odBoxOk 8
      ⟨417, 425, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_103 :
    m8b_15bbabb_odBoxOk 8
      ⟨425, 441, 16, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_104 :
    m8b_15bbabb_odBoxOk 8
      ⟨441, 457, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_105 :
    m8b_15bbabb_odBoxOk 8
      ⟨457, 473, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_106 :
    m8b_15bbabb_odBoxOk 8
      ⟨473, 489, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_107 :
    m8b_15bbabb_odBoxOk 8
      ⟨489, 505, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_108 :
    m8b_15bbabb_odBoxOk 8
      ⟨505, 521, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_109 :
    m8b_15bbabb_odBoxOk 8
      ⟨521, 537, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_110 :
    m8b_15bbabb_odBoxOk 8
      ⟨537, 553, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_111 :
    m8b_15bbabb_odBoxOk 8
      ⟨553, 569, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_112 :
    m8b_15bbabb_odBoxOk 8
      ⟨569, 585, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_113 :
    m8b_15bbabb_odBoxOk 8
      ⟨585, 601, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_114 :
    m8b_15bbabb_odBoxOk 8
      ⟨601, 617, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_115 :
    m8b_15bbabb_odBoxOk 8
      ⟨617, 633, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_116 :
    m8b_15bbabb_odBoxOk 8
      ⟨633, 649, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_117 :
    m8b_15bbabb_odBoxOk 8
      ⟨649, 681, 16, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_118 :
    m8b_15bbabb_odBoxOk 8
      ⟨681, 713, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_119 :
    m8b_15bbabb_odBoxOk 8
      ⟨1426, 1481, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_120 :
    m8b_15bbabb_odBoxOk 8
      ⟨1481, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbabb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbabb_pPos m8b_15bbabb_pNeg m8b_15bbabb_pPosCol m8b_15bbabb_pNegCol
      4122 4124 10875 10880 8000 8
      48 1
      207 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbabb_pPos m8b_15bbabb_pNeg m8b_15bbabb_pPosCol m8b_15bbabb_pNegCol
      4122 4124 10875 10880 8000 8
      48 1
      9 1 (m8b_15bbabb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_59 <|
  hr
private theorem m8b_15bbabb_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbabb_pPos m8b_15bbabb_pNeg m8b_15bbabb_pPosCol m8b_15bbabb_pNegCol
      4122 4124 10875 10880 8000 8
      48 1
      1481 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbabb_pPos m8b_15bbabb_pNeg m8b_15bbabb_pPosCol m8b_15bbabb_pNegCol
      4122 4124 10875 10880 8000 8
      48 1
      207 16 (m8b_15bbabb_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_119 <|
  hr
private theorem m8b_15bbabb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbabb_pPos m8b_15bbabb_pNeg m8b_15bbabb_pPosCol m8b_15bbabb_pNegCol
      4122 4124 10875 10880 8000 8
      48 1
      1481 32 m8b_15bbabb_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbabb_od8_120 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_15bbabb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbabb_pPos m8b_15bbabb_pNeg m8b_15bbabb_pPosCol m8b_15bbabb_pNegCol
      4122 4124 10875 10880 8000 8
      48 1
      9 1 m8b_15bbabb_od8_boxes = true :=
  m8b_15bbabb_od8_ok_s0 <|
  m8b_15bbabb_od8_ok_s1 <|
  m8b_15bbabb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
