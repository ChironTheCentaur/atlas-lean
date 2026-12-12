/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103aCore

/-!
# Mixed Odd Chunk 6 for `[0.5177,0.51805]x[1.396,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6q1_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03a_od6_0 :
    b6q1_03a_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_1 :
    b6q1_03a_odBoxOk 6
      ⟨113, 115, 16, 41, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_2 :
    b6q1_03a_odBoxOk 6
      ⟨115, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_3 :
    b6q1_03a_odBoxOk 6
      ⟨117, 118, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_4 :
    b6q1_03a_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_5 :
    b6q1_03a_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_6 :
    b6q1_03a_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_7 :
    b6q1_03a_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_8 :
    b6q1_03a_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_9 :
    b6q1_03a_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_10 :
    b6q1_03a_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_11 :
    b6q1_03a_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_12 :
    b6q1_03a_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_13 :
    b6q1_03a_odBoxOk 6
      ⟨249, 250, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_14 :
    b6q1_03a_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_15 :
    b6q1_03a_odBoxOk 6
      ⟨501, 502, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_16 :
    b6q1_03a_odBoxOk 6
      ⟨502, 503, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_17 :
    b6q1_03a_odBoxOk 6
      ⟨503, 504, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_18 :
    b6q1_03a_odBoxOk 6
      ⟨504, 505, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_19 :
    b6q1_03a_odBoxOk 6
      ⟨1010, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_20 :
    b6q1_03a_odBoxOk 6
      ⟨1011, 1012, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_21 :
    b6q1_03a_odBoxOk 6
      ⟨506, 507, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_22 :
    b6q1_03a_odBoxOk 6
      ⟨507, 508, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_23 :
    b6q1_03a_odBoxOk 6
      ⟨508, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_24 :
    b6q1_03a_odBoxOk 6
      ⟨509, 510, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_25 :
    b6q1_03a_odBoxOk 6
      ⟨255, 256, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_26 :
    b6q1_03a_odBoxOk 6
      ⟨256, 257, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_27 :
    b6q1_03a_odBoxOk 6
      ⟨257, 258, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_28 :
    b6q1_03a_odBoxOk 6
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_29 :
    b6q1_03a_odBoxOk 6
      ⟨259, 260, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_30 :
    b6q1_03a_odBoxOk 6
      ⟨130, 131, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_31 :
    b6q1_03a_odBoxOk 6
      ⟨131, 132, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_32 :
    b6q1_03a_odBoxOk 6
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_33 :
    b6q1_03a_odBoxOk 6
      ⟨133, 134, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_34 :
    b6q1_03a_odBoxOk 6
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_35 :
    b6q1_03a_odBoxOk 6
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_36 :
    b6q1_03a_odBoxOk 6
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_37 :
    b6q1_03a_odBoxOk 6
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_38 :
    b6q1_03a_odBoxOk 6
      ⟨69, 70, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_39 :
    b6q1_03a_odBoxOk 6
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_40 :
    b6q1_03a_odBoxOk 6
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_41 :
    b6q1_03a_odBoxOk 6
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_42 :
    b6q1_03a_odBoxOk 6
      ⟨73, 74, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_43 :
    b6q1_03a_odBoxOk 6
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_44 :
    b6q1_03a_odBoxOk 6
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_45 :
    b6q1_03a_odBoxOk 6
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_46 :
    b6q1_03a_odBoxOk 6
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_47 :
    b6q1_03a_odBoxOk 6
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_48 :
    b6q1_03a_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_49 :
    b6q1_03a_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_50 :
    b6q1_03a_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_51 :
    b6q1_03a_odBoxOk 6
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_52 :
    b6q1_03a_odBoxOk 6
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_53 :
    b6q1_03a_odBoxOk 6
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_54 :
    b6q1_03a_odBoxOk 6
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_55 :
    b6q1_03a_odBoxOk 6
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_56 :
    b6q1_03a_odBoxOk 6
      ⟨87, 88, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_57 :
    b6q1_03a_odBoxOk 6
      ⟨88, 89, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_58 :
    b6q1_03a_odBoxOk 6
      ⟨89, 90, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_59 :
    b6q1_03a_odBoxOk 6
      ⟨90, 91, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_60 :
    b6q1_03a_odBoxOk 6
      ⟨182, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_61 :
    b6q1_03a_odBoxOk 6
      ⟨183, 184, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_62 :
    b6q1_03a_odBoxOk 6
      ⟨184, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_63 :
    b6q1_03a_odBoxOk 6
      ⟨185, 186, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_64 :
    b6q1_03a_odBoxOk 6
      ⟨186, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_65 :
    b6q1_03a_odBoxOk 6
      ⟨187, 188, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_66 :
    b6q1_03a_odBoxOk 6
      ⟨188, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_67 :
    b6q1_03a_odBoxOk 6
      ⟨189, 190, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_68 :
    b6q1_03a_odBoxOk 6
      ⟨190, 191, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_69 :
    b6q1_03a_odBoxOk 6
      ⟨191, 192, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_70 :
    b6q1_03a_odBoxOk 6
      ⟨384, 385, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_71 :
    b6q1_03a_odBoxOk 6
      ⟨385, 386, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_72 :
    b6q1_03a_odBoxOk 6
      ⟨386, 387, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_73 :
    b6q1_03a_odBoxOk 6
      ⟨387, 388, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_74 :
    b6q1_03a_odBoxOk 6
      ⟨388, 389, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_75 :
    b6q1_03a_odBoxOk 6
      ⟨389, 390, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_76 :
    b6q1_03a_odBoxOk 6
      ⟨390, 391, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_77 :
    b6q1_03a_odBoxOk 6
      ⟨391, 392, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_78 :
    b6q1_03a_odBoxOk 6
      ⟨392, 393, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_79 :
    b6q1_03a_odBoxOk 6
      ⟨393, 394, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_80 :
    b6q1_03a_odBoxOk 6
      ⟨394, 395, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_81 :
    b6q1_03a_odBoxOk 6
      ⟨395, 396, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_82 :
    b6q1_03a_odBoxOk 6
      ⟨396, 397, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_83 :
    b6q1_03a_odBoxOk 6
      ⟨397, 398, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_84 :
    b6q1_03a_odBoxOk 6
      ⟨199, 200, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_85 :
    b6q1_03a_odBoxOk 6
      ⟨200, 201, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_86 :
    b6q1_03a_odBoxOk 6
      ⟨201, 202, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_87 :
    b6q1_03a_odBoxOk 6
      ⟨202, 203, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_88 :
    b6q1_03a_odBoxOk 6
      ⟨203, 204, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_89 :
    b6q1_03a_odBoxOk 6
      ⟨204, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_90 :
    b6q1_03a_odBoxOk 6
      ⟨205, 206, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_91 :
    b6q1_03a_odBoxOk 6
      ⟨206, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_92 :
    b6q1_03a_odBoxOk 6
      ⟨207, 209, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_93 :
    b6q1_03a_odBoxOk 6
      ⟨209, 211, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_94 :
    b6q1_03a_odBoxOk 6
      ⟨211, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_95 :
    b6q1_03a_odBoxOk 6
      ⟨213, 215, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_96 :
    b6q1_03a_odBoxOk 6
      ⟨215, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_97 :
    b6q1_03a_odBoxOk 6
      ⟨217, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_98 :
    b6q1_03a_odBoxOk 6
      ⟨219, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_99 :
    b6q1_03a_odBoxOk 6
      ⟨221, 223, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_100 :
    b6q1_03a_odBoxOk 6
      ⟨223, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_101 :
    b6q1_03a_odBoxOk 6
      ⟨225, 227, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_102 :
    b6q1_03a_odBoxOk 6
      ⟨227, 231, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_103 :
    b6q1_03a_odBoxOk 6
      ⟨231, 235, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_104 :
    b6q1_03a_odBoxOk 6
      ⟨235, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_105 :
    b6q1_03a_odBoxOk 6
      ⟨239, 243, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_106 :
    b6q1_03a_odBoxOk 6
      ⟨243, 247, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_107 :
    b6q1_03a_odBoxOk 6
      ⟨247, 251, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_108 :
    b6q1_03a_odBoxOk 6
      ⟨251, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_109 :
    b6q1_03a_odBoxOk 6
      ⟨255, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_110 :
    b6q1_03a_odBoxOk 6
      ⟨259, 263, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_111 :
    b6q1_03a_odBoxOk 6
      ⟨263, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_112 :
    b6q1_03a_odBoxOk 6
      ⟨267, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_113 :
    b6q1_03a_odBoxOk 6
      ⟨271, 279, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_114 :
    b6q1_03a_odBoxOk 6
      ⟨279, 287, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_115 :
    b6q1_03a_odBoxOk 6
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_116 :
    b6q1_03a_odBoxOk 6
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_117 :
    b6q1_03a_odBoxOk 6
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_118 :
    b6q1_03a_odBoxOk 6
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_119 :
    b6q1_03a_odBoxOk 6
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_120 :
    b6q1_03a_odBoxOk 6
      ⟨327, 335, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_121 :
    b6q1_03a_odBoxOk 6
      ⟨335, 343, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_122 :
    b6q1_03a_odBoxOk 6
      ⟨343, 351, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_123 :
    b6q1_03a_odBoxOk 6
      ⟨351, 359, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_124 :
    b6q1_03a_odBoxOk 6
      ⟨359, 367, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_125 :
    b6q1_03a_odBoxOk 6
      ⟨367, 375, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_126 :
    b6q1_03a_odBoxOk 6
      ⟨375, 391, 16, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_127 :
    b6q1_03a_odBoxOk 6
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_128 :
    b6q1_03a_odBoxOk 6
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_129 :
    b6q1_03a_odBoxOk 6
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_130 :
    b6q1_03a_odBoxOk 6
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_131 :
    b6q1_03a_odBoxOk 6
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_132 :
    b6q1_03a_odBoxOk 6
      ⟨471, 487, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_133 :
    b6q1_03a_odBoxOk 6
      ⟨487, 503, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_134 :
    b6q1_03a_odBoxOk 6
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_135 :
    b6q1_03a_odBoxOk 6
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_136 :
    b6q1_03a_odBoxOk 6
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_137 :
    b6q1_03a_odBoxOk 6
      ⟨551, 567, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_138 :
    b6q1_03a_odBoxOk 6
      ⟨567, 583, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_139 :
    b6q1_03a_odBoxOk 6
      ⟨583, 599, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_140 :
    b6q1_03a_odBoxOk 6
      ⟨599, 631, 16, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_141 :
    b6q1_03a_odBoxOk 6
      ⟨631, 663, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_142 :
    b6q1_03a_odBoxOk 6
      ⟨663, 695, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_143 :
    b6q1_03a_odBoxOk 6
      ⟨695, 727, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_144 :
    b6q1_03a_odBoxOk 6
      ⟨727, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 6
      48 1
      91 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 6
      48 1
      7 1 (b6q1_03a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_59 <|
  hr
private theorem b6q1_03a_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 6
      48 1
      327 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 6
      48 1
      91 8 (b6q1_03a_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_119 <|
  hr
private theorem b6q1_03a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 6
      48 1
      327 16 b6q1_03a_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03a_od6_144 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03a_pPos b6q1_03a_pNeg b6q1_03a_pPosCol b6q1_03a_pNegCol
      10354 10361 27920 27930 20000 6
      48 1
      7 1 b6q1_03a_od6_boxes = true :=
  b6q1_03a_od6_ok_s0 <|
  b6q1_03a_od6_ok_s1 <|
  b6q1_03a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
