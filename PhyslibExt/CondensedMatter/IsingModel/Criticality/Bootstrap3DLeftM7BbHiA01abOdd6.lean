/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA01abCore

/-!
# Mixed Odd Chunk 6 for `[0.51275,0.5135]x[1.36125,1.363125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bbha_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbha_01ab_od6_0 :
    m7bbha_01ab_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_1 :
    m7bbha_01ab_odBoxOk 6
      ⟨57, 58, 8, 41, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_2 :
    m7bbha_01ab_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_3 :
    m7bbha_01ab_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_4 :
    m7bbha_01ab_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_5 :
    m7bbha_01ab_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_6 :
    m7bbha_01ab_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_7 :
    m7bbha_01ab_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_8 :
    m7bbha_01ab_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_9 :
    m7bbha_01ab_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_10 :
    m7bbha_01ab_odBoxOk 6
      ⟨244, 245, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_11 :
    m7bbha_01ab_odBoxOk 6
      ⟨245, 246, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_12 :
    m7bbha_01ab_odBoxOk 6
      ⟨246, 247, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_13 :
    m7bbha_01ab_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_14 :
    m7bbha_01ab_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_15 :
    m7bbha_01ab_odBoxOk 6
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_16 :
    m7bbha_01ab_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_17 :
    m7bbha_01ab_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_18 :
    m7bbha_01ab_odBoxOk 6
      ⟨126, 127, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_19 :
    m7bbha_01ab_odBoxOk 6
      ⟨127, 128, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_20 :
    m7bbha_01ab_odBoxOk 6
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_21 :
    m7bbha_01ab_odBoxOk 6
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_22 :
    m7bbha_01ab_odBoxOk 6
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_23 :
    m7bbha_01ab_odBoxOk 6
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_24 :
    m7bbha_01ab_odBoxOk 6
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_25 :
    m7bbha_01ab_odBoxOk 6
      ⟨133, 134, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_26 :
    m7bbha_01ab_odBoxOk 6
      ⟨67, 68, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_27 :
    m7bbha_01ab_odBoxOk 6
      ⟨68, 69, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_28 :
    m7bbha_01ab_odBoxOk 6
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_29 :
    m7bbha_01ab_odBoxOk 6
      ⟨70, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_30 :
    m7bbha_01ab_odBoxOk 6
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_31 :
    m7bbha_01ab_odBoxOk 6
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_32 :
    m7bbha_01ab_odBoxOk 6
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_33 :
    m7bbha_01ab_odBoxOk 6
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_34 :
    m7bbha_01ab_odBoxOk 6
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_35 :
    m7bbha_01ab_odBoxOk 6
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_36 :
    m7bbha_01ab_odBoxOk 6
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_37 :
    m7bbha_01ab_odBoxOk 6
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_38 :
    m7bbha_01ab_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_39 :
    m7bbha_01ab_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_40 :
    m7bbha_01ab_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_41 :
    m7bbha_01ab_odBoxOk 6
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_42 :
    m7bbha_01ab_odBoxOk 6
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_43 :
    m7bbha_01ab_odBoxOk 6
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_44 :
    m7bbha_01ab_odBoxOk 6
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_45 :
    m7bbha_01ab_odBoxOk 6
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_46 :
    m7bbha_01ab_odBoxOk 6
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_47 :
    m7bbha_01ab_odBoxOk 6
      ⟨88, 89, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_48 :
    m7bbha_01ab_odBoxOk 6
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_49 :
    m7bbha_01ab_odBoxOk 6
      ⟨90, 91, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_50 :
    m7bbha_01ab_odBoxOk 6
      ⟨91, 92, 8, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_51 :
    m7bbha_01ab_odBoxOk 6
      ⟨184, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_52 :
    m7bbha_01ab_odBoxOk 6
      ⟨185, 186, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_53 :
    m7bbha_01ab_odBoxOk 6
      ⟨186, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_54 :
    m7bbha_01ab_odBoxOk 6
      ⟨187, 188, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_55 :
    m7bbha_01ab_odBoxOk 6
      ⟨188, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_56 :
    m7bbha_01ab_odBoxOk 6
      ⟨189, 190, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_57 :
    m7bbha_01ab_odBoxOk 6
      ⟨190, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_58 :
    m7bbha_01ab_odBoxOk 6
      ⟨191, 192, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_59 :
    m7bbha_01ab_odBoxOk 6
      ⟨192, 193, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_60 :
    m7bbha_01ab_odBoxOk 6
      ⟨193, 194, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_61 :
    m7bbha_01ab_odBoxOk 6
      ⟨194, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_62 :
    m7bbha_01ab_odBoxOk 6
      ⟨195, 196, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_63 :
    m7bbha_01ab_odBoxOk 6
      ⟨196, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_64 :
    m7bbha_01ab_odBoxOk 6
      ⟨197, 198, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_65 :
    m7bbha_01ab_odBoxOk 6
      ⟨198, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_66 :
    m7bbha_01ab_odBoxOk 6
      ⟨199, 201, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_67 :
    m7bbha_01ab_odBoxOk 6
      ⟨201, 203, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_68 :
    m7bbha_01ab_odBoxOk 6
      ⟨203, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_69 :
    m7bbha_01ab_odBoxOk 6
      ⟨205, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_70 :
    m7bbha_01ab_odBoxOk 6
      ⟨207, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_71 :
    m7bbha_01ab_odBoxOk 6
      ⟨209, 211, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_72 :
    m7bbha_01ab_odBoxOk 6
      ⟨211, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_73 :
    m7bbha_01ab_odBoxOk 6
      ⟨213, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_74 :
    m7bbha_01ab_odBoxOk 6
      ⟨215, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_75 :
    m7bbha_01ab_odBoxOk 6
      ⟨217, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_76 :
    m7bbha_01ab_odBoxOk 6
      ⟨219, 223, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_77 :
    m7bbha_01ab_odBoxOk 6
      ⟨223, 227, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_78 :
    m7bbha_01ab_odBoxOk 6
      ⟨227, 231, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_79 :
    m7bbha_01ab_odBoxOk 6
      ⟨231, 235, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_80 :
    m7bbha_01ab_odBoxOk 6
      ⟨235, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_81 :
    m7bbha_01ab_odBoxOk 6
      ⟨239, 243, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_82 :
    m7bbha_01ab_odBoxOk 6
      ⟨243, 247, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_83 :
    m7bbha_01ab_odBoxOk 6
      ⟨247, 251, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_84 :
    m7bbha_01ab_odBoxOk 6
      ⟨251, 255, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_85 :
    m7bbha_01ab_odBoxOk 6
      ⟨255, 263, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_86 :
    m7bbha_01ab_odBoxOk 6
      ⟨263, 271, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_87 :
    m7bbha_01ab_odBoxOk 6
      ⟨271, 279, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_88 :
    m7bbha_01ab_odBoxOk 6
      ⟨279, 287, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_89 :
    m7bbha_01ab_odBoxOk 6
      ⟨287, 295, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_90 :
    m7bbha_01ab_odBoxOk 6
      ⟨295, 303, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_91 :
    m7bbha_01ab_odBoxOk 6
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_92 :
    m7bbha_01ab_odBoxOk 6
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_93 :
    m7bbha_01ab_odBoxOk 6
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_94 :
    m7bbha_01ab_odBoxOk 6
      ⟨327, 335, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_95 :
    m7bbha_01ab_odBoxOk 6
      ⟨335, 351, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_96 :
    m7bbha_01ab_odBoxOk 6
      ⟨351, 367, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_97 :
    m7bbha_01ab_odBoxOk 6
      ⟨367, 383, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_98 :
    m7bbha_01ab_odBoxOk 6
      ⟨383, 399, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_99 :
    m7bbha_01ab_odBoxOk 6
      ⟨399, 415, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_100 :
    m7bbha_01ab_odBoxOk 6
      ⟨415, 431, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_101 :
    m7bbha_01ab_odBoxOk 6
      ⟨431, 447, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_102 :
    m7bbha_01ab_odBoxOk 6
      ⟨447, 463, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_103 :
    m7bbha_01ab_odBoxOk 6
      ⟨463, 479, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_104 :
    m7bbha_01ab_odBoxOk 6
      ⟨479, 495, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_105 :
    m7bbha_01ab_odBoxOk 6
      ⟨495, 511, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_106 :
    m7bbha_01ab_odBoxOk 6
      ⟨511, 543, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_107 :
    m7bbha_01ab_odBoxOk 6
      ⟨543, 575, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_108 :
    m7bbha_01ab_odBoxOk 6
      ⟨575, 607, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_109 :
    m7bbha_01ab_odBoxOk 6
      ⟨607, 639, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_110 :
    m7bbha_01ab_odBoxOk 6
      ⟨639, 671, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_111 :
    m7bbha_01ab_odBoxOk 6
      ⟨671, 703, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_112 :
    m7bbha_01ab_odBoxOk 6
      ⟨703, 735, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_113 :
    m7bbha_01ab_odBoxOk 6
      ⟨735, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_01ab_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_01ab_pPos m7bbha_01ab_pNeg m7bbha_01ab_pPosCol m7bbha_01ab_pNegCol
      4102 4108 10890 10905 8000 6
      48 1
      193 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_01ab_pPos m7bbha_01ab_pNeg m7bbha_01ab_pPosCol m7bbha_01ab_pNegCol
      4102 4108 10890 10905 8000 6
      48 1
      7 1 (m7bbha_01ab_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_59 <|
  hr
private theorem m7bbha_01ab_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_01ab_pPos m7bbha_01ab_pNeg m7bbha_01ab_pPosCol m7bbha_01ab_pNegCol
      4102 4108 10890 10905 8000 6
      48 1
      193 16 m7bbha_01ab_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_01ab_od6_113 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbha_01ab_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_01ab_pPos m7bbha_01ab_pNeg m7bbha_01ab_pPosCol m7bbha_01ab_pNegCol
      4102 4108 10890 10905 8000 6
      48 1
      7 1 m7bbha_01ab_od6_boxes = true :=
  m7bbha_01ab_od6_ok_s0 <|
  m7bbha_01ab_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
