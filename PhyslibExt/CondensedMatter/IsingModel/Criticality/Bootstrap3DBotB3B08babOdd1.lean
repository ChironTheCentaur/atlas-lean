/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08babCore

/-!
# Mixed Odd Chunk 1 for `[0.5177,0.5184]x[1.311,1.3125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b3b_08bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_08bab_od1_0 :
    b3b_08bab_odBoxOk 1
      ⟨128, 129, 64, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_1 :
    b3b_08bab_odBoxOk 1
      ⟨129, 131, 64, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_2 :
    b3b_08bab_odBoxOk 1
      ⟨131, 133, 64, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_3 :
    b3b_08bab_odBoxOk 1
      ⟨133, 135, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_4 :
    b3b_08bab_odBoxOk 1
      ⟨135, 137, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_5 :
    b3b_08bab_odBoxOk 1
      ⟨137, 141, 64, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_6 :
    b3b_08bab_odBoxOk 1
      ⟨141, 145, 64, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_7 :
    b3b_08bab_odBoxOk 1
      ⟨145, 149, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_8 :
    b3b_08bab_odBoxOk 1
      ⟨149, 153, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_9 :
    b3b_08bab_odBoxOk 1
      ⟨153, 157, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_10 :
    b3b_08bab_odBoxOk 1
      ⟨157, 161, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_11 :
    b3b_08bab_odBoxOk 1
      ⟨161, 165, 64, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_12 :
    b3b_08bab_odBoxOk 1
      ⟨165, 169, 64, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_13 :
    b3b_08bab_odBoxOk 1
      ⟨169, 173, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_14 :
    b3b_08bab_odBoxOk 1
      ⟨173, 177, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_15 :
    b3b_08bab_odBoxOk 1
      ⟨177, 181, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_16 :
    b3b_08bab_odBoxOk 1
      ⟨181, 185, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_17 :
    b3b_08bab_odBoxOk 1
      ⟨185, 189, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_18 :
    b3b_08bab_odBoxOk 1
      ⟨189, 193, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_19 :
    b3b_08bab_odBoxOk 1
      ⟨193, 197, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_20 :
    b3b_08bab_odBoxOk 1
      ⟨197, 201, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_21 :
    b3b_08bab_odBoxOk 1
      ⟨201, 209, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_22 :
    b3b_08bab_odBoxOk 1
      ⟨209, 217, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_23 :
    b3b_08bab_odBoxOk 1
      ⟨217, 225, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_24 :
    b3b_08bab_odBoxOk 1
      ⟨225, 233, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_25 :
    b3b_08bab_odBoxOk 1
      ⟨233, 241, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_26 :
    b3b_08bab_odBoxOk 1
      ⟨241, 249, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_27 :
    b3b_08bab_odBoxOk 1
      ⟨249, 257, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_28 :
    b3b_08bab_odBoxOk 1
      ⟨257, 265, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_29 :
    b3b_08bab_odBoxOk 1
      ⟨265, 273, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_30 :
    b3b_08bab_odBoxOk 1
      ⟨273, 281, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_31 :
    b3b_08bab_odBoxOk 1
      ⟨281, 289, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_32 :
    b3b_08bab_odBoxOk 1
      ⟨289, 297, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_33 :
    b3b_08bab_odBoxOk 1
      ⟨297, 305, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_34 :
    b3b_08bab_odBoxOk 1
      ⟨305, 313, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_35 :
    b3b_08bab_odBoxOk 1
      ⟨313, 321, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_36 :
    b3b_08bab_odBoxOk 1
      ⟨321, 329, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_37 :
    b3b_08bab_odBoxOk 1
      ⟨329, 337, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_38 :
    b3b_08bab_odBoxOk 1
      ⟨337, 345, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_39 :
    b3b_08bab_odBoxOk 1
      ⟨345, 353, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_40 :
    b3b_08bab_odBoxOk 1
      ⟨353, 361, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_41 :
    b3b_08bab_odBoxOk 1
      ⟨361, 369, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_42 :
    b3b_08bab_odBoxOk 1
      ⟨369, 377, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_43 :
    b3b_08bab_odBoxOk 1
      ⟨377, 385, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_44 :
    b3b_08bab_odBoxOk 1
      ⟨385, 393, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_45 :
    b3b_08bab_odBoxOk 1
      ⟨393, 401, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_46 :
    b3b_08bab_odBoxOk 1
      ⟨401, 409, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_47 :
    b3b_08bab_odBoxOk 1
      ⟨409, 417, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_48 :
    b3b_08bab_odBoxOk 1
      ⟨417, 425, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_49 :
    b3b_08bab_odBoxOk 1
      ⟨425, 433, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_50 :
    b3b_08bab_odBoxOk 1
      ⟨433, 441, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_51 :
    b3b_08bab_odBoxOk 1
      ⟨441, 449, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_52 :
    b3b_08bab_odBoxOk 1
      ⟨449, 457, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_53 :
    b3b_08bab_odBoxOk 1
      ⟨457, 465, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_54 :
    b3b_08bab_odBoxOk 1
      ⟨465, 473, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_55 :
    b3b_08bab_odBoxOk 1
      ⟨473, 481, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_56 :
    b3b_08bab_odBoxOk 1
      ⟨481, 489, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_57 :
    b3b_08bab_odBoxOk 1
      ⟨489, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_58 :
    b3b_08bab_odBoxOk 1
      ⟨497, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_59 :
    b3b_08bab_odBoxOk 1
      ⟨505, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_60 :
    b3b_08bab_odBoxOk 1
      ⟨513, 521, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_61 :
    b3b_08bab_odBoxOk 1
      ⟨521, 529, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_62 :
    b3b_08bab_odBoxOk 1
      ⟨529, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_63 :
    b3b_08bab_odBoxOk 1
      ⟨537, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_64 :
    b3b_08bab_odBoxOk 1
      ⟨545, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_65 :
    b3b_08bab_odBoxOk 1
      ⟨553, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_66 :
    b3b_08bab_odBoxOk 1
      ⟨561, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_67 :
    b3b_08bab_odBoxOk 1
      ⟨569, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_68 :
    b3b_08bab_odBoxOk 1
      ⟨577, 585, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_69 :
    b3b_08bab_odBoxOk 1
      ⟨585, 593, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_70 :
    b3b_08bab_odBoxOk 1
      ⟨593, 601, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_71 :
    b3b_08bab_odBoxOk 1
      ⟨601, 609, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_72 :
    b3b_08bab_odBoxOk 1
      ⟨609, 625, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_73 :
    b3b_08bab_odBoxOk 1
      ⟨625, 641, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_74 :
    b3b_08bab_odBoxOk 1
      ⟨641, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_75 :
    b3b_08bab_odBoxOk 1
      ⟨657, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_76 :
    b3b_08bab_odBoxOk 1
      ⟨673, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_77 :
    b3b_08bab_odBoxOk 1
      ⟨689, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_78 :
    b3b_08bab_odBoxOk 1
      ⟨705, 721, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_79 :
    b3b_08bab_odBoxOk 1
      ⟨721, 737, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_80 :
    b3b_08bab_odBoxOk 1
      ⟨737, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_81 :
    b3b_08bab_odBoxOk 1
      ⟨753, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_82 :
    b3b_08bab_odBoxOk 1
      ⟨769, 785, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_83 :
    b3b_08bab_odBoxOk 1
      ⟨785, 801, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_84 :
    b3b_08bab_odBoxOk 1
      ⟨801, 817, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_85 :
    b3b_08bab_odBoxOk 1
      ⟨817, 833, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_86 :
    b3b_08bab_odBoxOk 1
      ⟨833, 849, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_87 :
    b3b_08bab_odBoxOk 1
      ⟨849, 865, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_88 :
    b3b_08bab_odBoxOk 1
      ⟨865, 881, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_89 :
    b3b_08bab_odBoxOk 1
      ⟨881, 913, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_90 :
    b3b_08bab_odBoxOk 1
      ⟨913, 945, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_91 :
    b3b_08bab_odBoxOk 1
      ⟨945, 977, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_92 :
    b3b_08bab_odBoxOk 1
      ⟨977, 1009, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_93 :
    b3b_08bab_odBoxOk 1
      ⟨1009, 1041, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_94 :
    b3b_08bab_odBoxOk 1
      ⟨1041, 1073, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_95 :
    b3b_08bab_odBoxOk 1
      ⟨1073, 1105, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_96 :
    b3b_08bab_odBoxOk 1
      ⟨1105, 1137, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_97 :
    b3b_08bab_odBoxOk 1
      ⟨1137, 1169, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_98 :
    b3b_08bab_odBoxOk 1
      ⟨1169, 1201, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_99 :
    b3b_08bab_odBoxOk 1
      ⟨1201, 1233, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_100 :
    b3b_08bab_odBoxOk 1
      ⟨1233, 1265, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_101 :
    b3b_08bab_odBoxOk 1
      ⟨1265, 1297, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_102 :
    b3b_08bab_odBoxOk 1
      ⟨1297, 1329, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_103 :
    b3b_08bab_odBoxOk 1
      ⟨1329, 1393, 64, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_104 :
    b3b_08bab_odBoxOk 1
      ⟨1393, 1457, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_105 :
    b3b_08bab_odBoxOk 1
      ⟨1457, 1521, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_106 :
    b3b_08bab_odBoxOk 1
      ⟨1521, 1585, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_107 :
    b3b_08bab_odBoxOk 1
      ⟨1585, 1649, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_108 :
    b3b_08bab_odBoxOk 1
      ⟨1649, 1713, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_109 :
    b3b_08bab_odBoxOk 1
      ⟨1713, 1777, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_110 :
    b3b_08bab_odBoxOk 1
      ⟨1777, 1841, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_111 :
    b3b_08bab_odBoxOk 1
      ⟨1841, 1905, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_112 :
    b3b_08bab_odBoxOk 1
      ⟨1905, 1969, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_113 :
    b3b_08bab_odBoxOk 1
      ⟨1969, 2033, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_114 :
    b3b_08bab_odBoxOk 1
      ⟨2033, 2097, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_115 :
    b3b_08bab_odBoxOk 1
      ⟨2097, 2161, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_116 :
    b3b_08bab_odBoxOk 1
      ⟨2161, 2289, 64, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_117 :
    b3b_08bab_odBoxOk 1
      ⟨2289, 2417, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_118 :
    b3b_08bab_odBoxOk 1
      ⟨2417, 2545, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_119 :
    b3b_08bab_odBoxOk 1
      ⟨2545, 2673, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_120 :
    b3b_08bab_odBoxOk 1
      ⟨2673, 2801, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_121 :
    b3b_08bab_odBoxOk 1
      ⟨2801, 2929, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_122 :
    b3b_08bab_odBoxOk 1
      ⟨2929, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bab_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08bab_pPos b3b_08bab_pNeg b3b_08bab_pPosCol b3b_08bab_pNegCol
      5177 5184 13110 13125 10000 1
      48 1
      513 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08bab_pPos b3b_08bab_pNeg b3b_08bab_pPosCol b3b_08bab_pNegCol
      5177 5184 13110 13125 10000 1
      48 1
      2 1 (b3b_08bab_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_59 <|
  hr
private theorem b3b_08bab_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08bab_pPos b3b_08bab_pNeg b3b_08bab_pPosCol b3b_08bab_pNegCol
      5177 5184 13110 13125 10000 1
      48 1
      2673 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08bab_pPos b3b_08bab_pNeg b3b_08bab_pPosCol b3b_08bab_pNegCol
      5177 5184 13110 13125 10000 1
      48 1
      513 64 (b3b_08bab_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_119 <|
  hr
private theorem b3b_08bab_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08bab_pPos b3b_08bab_pNeg b3b_08bab_pPosCol b3b_08bab_pNegCol
      5177 5184 13110 13125 10000 1
      48 1
      2673 64 b3b_08bab_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bab_od1_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_08bab_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08bab_pPos b3b_08bab_pNeg b3b_08bab_pPosCol b3b_08bab_pNegCol
      5177 5184 13110 13125 10000 1
      48 1
      2 1 b3b_08bab_od1_boxes = true :=
  b3b_08bab_od1_ok_s0 <|
  b3b_08bab_od1_ok_s1 <|
  b3b_08bab_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
