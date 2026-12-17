/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B07bbbCore

/-!
# Mixed Odd Chunk 1 for `[0.5177,0.5184]x[1.3065,1.308]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b3b_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_07bbb_od1_0 :
    b3b_07bbb_odBoxOk 1
      ⟨64, 65, 32, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_1 :
    b3b_07bbb_odBoxOk 1
      ⟨65, 66, 32, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_2 :
    b3b_07bbb_odBoxOk 1
      ⟨66, 67, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_3 :
    b3b_07bbb_odBoxOk 1
      ⟨67, 68, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_4 :
    b3b_07bbb_odBoxOk 1
      ⟨34, 35, 16, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_5 :
    b3b_07bbb_odBoxOk 1
      ⟨35, 36, 16, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_6 :
    b3b_07bbb_odBoxOk 1
      ⟨36, 37, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_7 :
    b3b_07bbb_odBoxOk 1
      ⟨37, 38, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_8 :
    b3b_07bbb_odBoxOk 1
      ⟨38, 39, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_9 :
    b3b_07bbb_odBoxOk 1
      ⟨39, 40, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_10 :
    b3b_07bbb_odBoxOk 1
      ⟨80, 81, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_11 :
    b3b_07bbb_odBoxOk 1
      ⟨81, 83, 32, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_12 :
    b3b_07bbb_odBoxOk 1
      ⟨83, 85, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_13 :
    b3b_07bbb_odBoxOk 1
      ⟨85, 87, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_14 :
    b3b_07bbb_odBoxOk 1
      ⟨87, 89, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_15 :
    b3b_07bbb_odBoxOk 1
      ⟨89, 91, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_16 :
    b3b_07bbb_odBoxOk 1
      ⟨91, 93, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_17 :
    b3b_07bbb_odBoxOk 1
      ⟨93, 95, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_18 :
    b3b_07bbb_odBoxOk 1
      ⟨95, 97, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_19 :
    b3b_07bbb_odBoxOk 1
      ⟨97, 99, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_20 :
    b3b_07bbb_odBoxOk 1
      ⟨99, 101, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_21 :
    b3b_07bbb_odBoxOk 1
      ⟨101, 105, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_22 :
    b3b_07bbb_odBoxOk 1
      ⟨105, 109, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_23 :
    b3b_07bbb_odBoxOk 1
      ⟨109, 113, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_24 :
    b3b_07bbb_odBoxOk 1
      ⟨113, 117, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_25 :
    b3b_07bbb_odBoxOk 1
      ⟨117, 121, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_26 :
    b3b_07bbb_odBoxOk 1
      ⟨121, 125, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_27 :
    b3b_07bbb_odBoxOk 1
      ⟨125, 129, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_28 :
    b3b_07bbb_odBoxOk 1
      ⟨129, 133, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_29 :
    b3b_07bbb_odBoxOk 1
      ⟨133, 137, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_30 :
    b3b_07bbb_odBoxOk 1
      ⟨137, 141, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_31 :
    b3b_07bbb_odBoxOk 1
      ⟨141, 145, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_32 :
    b3b_07bbb_odBoxOk 1
      ⟨145, 149, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_33 :
    b3b_07bbb_odBoxOk 1
      ⟨149, 153, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_34 :
    b3b_07bbb_odBoxOk 1
      ⟨153, 157, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_35 :
    b3b_07bbb_odBoxOk 1
      ⟨157, 161, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_36 :
    b3b_07bbb_odBoxOk 1
      ⟨161, 165, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_37 :
    b3b_07bbb_odBoxOk 1
      ⟨165, 169, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_38 :
    b3b_07bbb_odBoxOk 1
      ⟨169, 173, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_39 :
    b3b_07bbb_odBoxOk 1
      ⟨173, 177, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_40 :
    b3b_07bbb_odBoxOk 1
      ⟨177, 181, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_41 :
    b3b_07bbb_odBoxOk 1
      ⟨181, 185, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_42 :
    b3b_07bbb_odBoxOk 1
      ⟨185, 189, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_43 :
    b3b_07bbb_odBoxOk 1
      ⟨189, 193, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_44 :
    b3b_07bbb_odBoxOk 1
      ⟨193, 197, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_45 :
    b3b_07bbb_odBoxOk 1
      ⟨197, 201, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_46 :
    b3b_07bbb_odBoxOk 1
      ⟨201, 205, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_47 :
    b3b_07bbb_odBoxOk 1
      ⟨205, 209, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_48 :
    b3b_07bbb_odBoxOk 1
      ⟨209, 213, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_49 :
    b3b_07bbb_odBoxOk 1
      ⟨213, 217, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_50 :
    b3b_07bbb_odBoxOk 1
      ⟨217, 221, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_51 :
    b3b_07bbb_odBoxOk 1
      ⟨221, 225, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_52 :
    b3b_07bbb_odBoxOk 1
      ⟨225, 229, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_53 :
    b3b_07bbb_odBoxOk 1
      ⟨229, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_54 :
    b3b_07bbb_odBoxOk 1
      ⟨233, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_55 :
    b3b_07bbb_odBoxOk 1
      ⟨237, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_56 :
    b3b_07bbb_odBoxOk 1
      ⟨241, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_57 :
    b3b_07bbb_odBoxOk 1
      ⟨245, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_58 :
    b3b_07bbb_odBoxOk 1
      ⟨249, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_59 :
    b3b_07bbb_odBoxOk 1
      ⟨253, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_60 :
    b3b_07bbb_odBoxOk 1
      ⟨257, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_61 :
    b3b_07bbb_odBoxOk 1
      ⟨261, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_62 :
    b3b_07bbb_odBoxOk 1
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_63 :
    b3b_07bbb_odBoxOk 1
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_64 :
    b3b_07bbb_odBoxOk 1
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_65 :
    b3b_07bbb_odBoxOk 1
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_66 :
    b3b_07bbb_odBoxOk 1
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_67 :
    b3b_07bbb_odBoxOk 1
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_68 :
    b3b_07bbb_odBoxOk 1
      ⟨289, 293, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_69 :
    b3b_07bbb_odBoxOk 1
      ⟨293, 297, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_70 :
    b3b_07bbb_odBoxOk 1
      ⟨297, 301, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_71 :
    b3b_07bbb_odBoxOk 1
      ⟨301, 305, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_72 :
    b3b_07bbb_odBoxOk 1
      ⟨305, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_73 :
    b3b_07bbb_odBoxOk 1
      ⟨313, 321, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_74 :
    b3b_07bbb_odBoxOk 1
      ⟨321, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_75 :
    b3b_07bbb_odBoxOk 1
      ⟨329, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_76 :
    b3b_07bbb_odBoxOk 1
      ⟨337, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_77 :
    b3b_07bbb_odBoxOk 1
      ⟨345, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_78 :
    b3b_07bbb_odBoxOk 1
      ⟨353, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_79 :
    b3b_07bbb_odBoxOk 1
      ⟨361, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_80 :
    b3b_07bbb_odBoxOk 1
      ⟨369, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_81 :
    b3b_07bbb_odBoxOk 1
      ⟨377, 385, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_82 :
    b3b_07bbb_odBoxOk 1
      ⟨385, 393, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_83 :
    b3b_07bbb_odBoxOk 1
      ⟨393, 401, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_84 :
    b3b_07bbb_odBoxOk 1
      ⟨401, 409, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_85 :
    b3b_07bbb_odBoxOk 1
      ⟨409, 417, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_86 :
    b3b_07bbb_odBoxOk 1
      ⟨417, 425, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_87 :
    b3b_07bbb_odBoxOk 1
      ⟨425, 433, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_88 :
    b3b_07bbb_odBoxOk 1
      ⟨433, 441, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_89 :
    b3b_07bbb_odBoxOk 1
      ⟨441, 457, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_90 :
    b3b_07bbb_odBoxOk 1
      ⟨457, 473, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_91 :
    b3b_07bbb_odBoxOk 1
      ⟨473, 489, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_92 :
    b3b_07bbb_odBoxOk 1
      ⟨489, 505, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_93 :
    b3b_07bbb_odBoxOk 1
      ⟨505, 521, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_94 :
    b3b_07bbb_odBoxOk 1
      ⟨521, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_95 :
    b3b_07bbb_odBoxOk 1
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_96 :
    b3b_07bbb_odBoxOk 1
      ⟨553, 569, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_97 :
    b3b_07bbb_odBoxOk 1
      ⟨569, 585, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_98 :
    b3b_07bbb_odBoxOk 1
      ⟨585, 601, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_99 :
    b3b_07bbb_odBoxOk 1
      ⟨601, 617, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_100 :
    b3b_07bbb_odBoxOk 1
      ⟨617, 633, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_101 :
    b3b_07bbb_odBoxOk 1
      ⟨633, 649, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_102 :
    b3b_07bbb_odBoxOk 1
      ⟨649, 665, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_103 :
    b3b_07bbb_odBoxOk 1
      ⟨665, 697, 32, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_104 :
    b3b_07bbb_odBoxOk 1
      ⟨697, 729, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_105 :
    b3b_07bbb_odBoxOk 1
      ⟨729, 761, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_106 :
    b3b_07bbb_odBoxOk 1
      ⟨761, 793, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_107 :
    b3b_07bbb_odBoxOk 1
      ⟨793, 825, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_108 :
    b3b_07bbb_odBoxOk 1
      ⟨825, 857, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_109 :
    b3b_07bbb_odBoxOk 1
      ⟨857, 889, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_110 :
    b3b_07bbb_odBoxOk 1
      ⟨889, 921, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_111 :
    b3b_07bbb_odBoxOk 1
      ⟨921, 953, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_112 :
    b3b_07bbb_odBoxOk 1
      ⟨953, 985, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_113 :
    b3b_07bbb_odBoxOk 1
      ⟨985, 1017, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_114 :
    b3b_07bbb_odBoxOk 1
      ⟨1017, 1049, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_115 :
    b3b_07bbb_odBoxOk 1
      ⟨1049, 1081, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_116 :
    b3b_07bbb_odBoxOk 1
      ⟨1081, 1145, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_117 :
    b3b_07bbb_odBoxOk 1
      ⟨1145, 1209, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_118 :
    b3b_07bbb_odBoxOk 1
      ⟨1209, 1273, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_119 :
    b3b_07bbb_odBoxOk 1
      ⟨1273, 1337, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_120 :
    b3b_07bbb_odBoxOk 1
      ⟨1337, 1401, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_121 :
    b3b_07bbb_odBoxOk 1
      ⟨1401, 1465, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_122 :
    b3b_07bbb_odBoxOk 1
      ⟨1465, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07bbb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07bbb_pPos b3b_07bbb_pNeg b3b_07bbb_pPosCol b3b_07bbb_pNegCol
      5177 5184 13065 13080 10000 1
      48 1
      257 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07bbb_pPos b3b_07bbb_pNeg b3b_07bbb_pPosCol b3b_07bbb_pNegCol
      5177 5184 13065 13080 10000 1
      48 1
      2 1 (b3b_07bbb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_59 <|
  hr
private theorem b3b_07bbb_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07bbb_pPos b3b_07bbb_pNeg b3b_07bbb_pPosCol b3b_07bbb_pNegCol
      5177 5184 13065 13080 10000 1
      48 1
      1337 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07bbb_pPos b3b_07bbb_pNeg b3b_07bbb_pPosCol b3b_07bbb_pNegCol
      5177 5184 13065 13080 10000 1
      48 1
      257 32 (b3b_07bbb_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_119 <|
  hr
private theorem b3b_07bbb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07bbb_pPos b3b_07bbb_pNeg b3b_07bbb_pPosCol b3b_07bbb_pNegCol
      5177 5184 13065 13080 10000 1
      48 1
      1337 32 b3b_07bbb_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07bbb_od1_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_07bbb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07bbb_pPos b3b_07bbb_pNeg b3b_07bbb_pPosCol b3b_07bbb_pNegCol
      5177 5184 13065 13080 10000 1
      48 1
      2 1 b3b_07bbb_od1_boxes = true :=
  b3b_07bbb_od1_ok_s0 <|
  b3b_07bbb_od1_ok_s1 <|
  b3b_07bbb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
