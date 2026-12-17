/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0305bCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.517]x[1.3885,1.389]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t03_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_05b_od6_0 :
    m9t03_05b_odBoxOk 6
      ⟨56, 57, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_1 :
    m9t03_05b_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_2 :
    m9t03_05b_odBoxOk 6
      ⟨58, 59, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_3 :
    m9t03_05b_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_4 :
    m9t03_05b_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_5 :
    m9t03_05b_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_6 :
    m9t03_05b_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_7 :
    m9t03_05b_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_8 :
    m9t03_05b_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_9 :
    m9t03_05b_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_10 :
    m9t03_05b_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_11 :
    m9t03_05b_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_12 :
    m9t03_05b_odBoxOk 6
      ⟨248, 249, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_13 :
    m9t03_05b_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_14 :
    m9t03_05b_odBoxOk 6
      ⟨499, 500, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_15 :
    m9t03_05b_odBoxOk 6
      ⟨500, 501, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_16 :
    m9t03_05b_odBoxOk 6
      ⟨1002, 1003, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_17 :
    m9t03_05b_odBoxOk 6
      ⟨1003, 1004, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_18 :
    m9t03_05b_odBoxOk 6
      ⟨1004, 1005, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_19 :
    m9t03_05b_odBoxOk 6
      ⟨1005, 1006, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_20 :
    m9t03_05b_odBoxOk 6
      ⟨1006, 1007, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_21 :
    m9t03_05b_odBoxOk 6
      ⟨1007, 1008, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_22 :
    m9t03_05b_odBoxOk 6
      ⟨504, 505, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_23 :
    m9t03_05b_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_24 :
    m9t03_05b_odBoxOk 6
      ⟨506, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_25 :
    m9t03_05b_odBoxOk 6
      ⟨507, 508, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_26 :
    m9t03_05b_odBoxOk 6
      ⟨254, 255, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_27 :
    m9t03_05b_odBoxOk 6
      ⟨255, 256, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_28 :
    m9t03_05b_odBoxOk 6
      ⟨256, 257, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_29 :
    m9t03_05b_odBoxOk 6
      ⟨257, 258, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_30 :
    m9t03_05b_odBoxOk 6
      ⟨129, 130, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_31 :
    m9t03_05b_odBoxOk 6
      ⟨130, 131, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_32 :
    m9t03_05b_odBoxOk 6
      ⟨131, 132, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_33 :
    m9t03_05b_odBoxOk 6
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_34 :
    m9t03_05b_odBoxOk 6
      ⟨133, 134, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_35 :
    m9t03_05b_odBoxOk 6
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_36 :
    m9t03_05b_odBoxOk 6
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_37 :
    m9t03_05b_odBoxOk 6
      ⟨68, 69, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_38 :
    m9t03_05b_odBoxOk 6
      ⟨69, 70, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_39 :
    m9t03_05b_odBoxOk 6
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_40 :
    m9t03_05b_odBoxOk 6
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_41 :
    m9t03_05b_odBoxOk 6
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_42 :
    m9t03_05b_odBoxOk 6
      ⟨73, 74, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_43 :
    m9t03_05b_odBoxOk 6
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_44 :
    m9t03_05b_odBoxOk 6
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_45 :
    m9t03_05b_odBoxOk 6
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_46 :
    m9t03_05b_odBoxOk 6
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_47 :
    m9t03_05b_odBoxOk 6
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_48 :
    m9t03_05b_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_49 :
    m9t03_05b_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_50 :
    m9t03_05b_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_51 :
    m9t03_05b_odBoxOk 6
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_52 :
    m9t03_05b_odBoxOk 6
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_53 :
    m9t03_05b_odBoxOk 6
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_54 :
    m9t03_05b_odBoxOk 6
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_55 :
    m9t03_05b_odBoxOk 6
      ⟨86, 87, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_56 :
    m9t03_05b_odBoxOk 6
      ⟨87, 88, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_57 :
    m9t03_05b_odBoxOk 6
      ⟨88, 89, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_58 :
    m9t03_05b_odBoxOk 6
      ⟨89, 90, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_59 :
    m9t03_05b_odBoxOk 6
      ⟨90, 91, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_60 :
    m9t03_05b_odBoxOk 6
      ⟨182, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_61 :
    m9t03_05b_odBoxOk 6
      ⟨183, 184, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_62 :
    m9t03_05b_odBoxOk 6
      ⟨184, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_63 :
    m9t03_05b_odBoxOk 6
      ⟨185, 186, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_64 :
    m9t03_05b_odBoxOk 6
      ⟨186, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_65 :
    m9t03_05b_odBoxOk 6
      ⟨187, 188, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_66 :
    m9t03_05b_odBoxOk 6
      ⟨188, 189, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_67 :
    m9t03_05b_odBoxOk 6
      ⟨189, 190, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_68 :
    m9t03_05b_odBoxOk 6
      ⟨190, 191, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_69 :
    m9t03_05b_odBoxOk 6
      ⟨191, 192, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_70 :
    m9t03_05b_odBoxOk 6
      ⟨192, 193, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_71 :
    m9t03_05b_odBoxOk 6
      ⟨193, 194, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_72 :
    m9t03_05b_odBoxOk 6
      ⟨194, 195, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_73 :
    m9t03_05b_odBoxOk 6
      ⟨195, 196, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_74 :
    m9t03_05b_odBoxOk 6
      ⟨196, 197, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_75 :
    m9t03_05b_odBoxOk 6
      ⟨197, 198, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_76 :
    m9t03_05b_odBoxOk 6
      ⟨198, 199, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_77 :
    m9t03_05b_odBoxOk 6
      ⟨199, 200, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_78 :
    m9t03_05b_odBoxOk 6
      ⟨200, 201, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_79 :
    m9t03_05b_odBoxOk 6
      ⟨201, 202, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_80 :
    m9t03_05b_odBoxOk 6
      ⟨202, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_81 :
    m9t03_05b_odBoxOk 6
      ⟨203, 204, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_82 :
    m9t03_05b_odBoxOk 6
      ⟨204, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_83 :
    m9t03_05b_odBoxOk 6
      ⟨205, 207, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_84 :
    m9t03_05b_odBoxOk 6
      ⟨207, 209, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_85 :
    m9t03_05b_odBoxOk 6
      ⟨209, 211, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_86 :
    m9t03_05b_odBoxOk 6
      ⟨211, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_87 :
    m9t03_05b_odBoxOk 6
      ⟨213, 215, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_88 :
    m9t03_05b_odBoxOk 6
      ⟨215, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_89 :
    m9t03_05b_odBoxOk 6
      ⟨217, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_90 :
    m9t03_05b_odBoxOk 6
      ⟨219, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_91 :
    m9t03_05b_odBoxOk 6
      ⟨221, 223, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_92 :
    m9t03_05b_odBoxOk 6
      ⟨223, 227, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_93 :
    m9t03_05b_odBoxOk 6
      ⟨227, 231, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_94 :
    m9t03_05b_odBoxOk 6
      ⟨231, 235, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_95 :
    m9t03_05b_odBoxOk 6
      ⟨235, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_96 :
    m9t03_05b_odBoxOk 6
      ⟨239, 243, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_97 :
    m9t03_05b_odBoxOk 6
      ⟨243, 247, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_98 :
    m9t03_05b_odBoxOk 6
      ⟨247, 251, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_99 :
    m9t03_05b_odBoxOk 6
      ⟨251, 255, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_100 :
    m9t03_05b_odBoxOk 6
      ⟨255, 259, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_101 :
    m9t03_05b_odBoxOk 6
      ⟨259, 263, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_102 :
    m9t03_05b_odBoxOk 6
      ⟨263, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_103 :
    m9t03_05b_odBoxOk 6
      ⟨267, 275, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_104 :
    m9t03_05b_odBoxOk 6
      ⟨275, 283, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_105 :
    m9t03_05b_odBoxOk 6
      ⟨283, 291, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_106 :
    m9t03_05b_odBoxOk 6
      ⟨291, 299, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_107 :
    m9t03_05b_odBoxOk 6
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_108 :
    m9t03_05b_odBoxOk 6
      ⟨307, 315, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_109 :
    m9t03_05b_odBoxOk 6
      ⟨315, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_110 :
    m9t03_05b_odBoxOk 6
      ⟨323, 331, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_111 :
    m9t03_05b_odBoxOk 6
      ⟨331, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_112 :
    m9t03_05b_odBoxOk 6
      ⟨339, 347, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_113 :
    m9t03_05b_odBoxOk 6
      ⟨347, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_114 :
    m9t03_05b_odBoxOk 6
      ⟨355, 363, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_115 :
    m9t03_05b_odBoxOk 6
      ⟨363, 371, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_116 :
    m9t03_05b_odBoxOk 6
      ⟨371, 387, 16, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_117 :
    m9t03_05b_odBoxOk 6
      ⟨387, 403, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_118 :
    m9t03_05b_odBoxOk 6
      ⟨403, 419, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_119 :
    m9t03_05b_odBoxOk 6
      ⟨419, 435, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_120 :
    m9t03_05b_odBoxOk 6
      ⟨435, 451, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_121 :
    m9t03_05b_odBoxOk 6
      ⟨451, 467, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_122 :
    m9t03_05b_odBoxOk 6
      ⟨467, 483, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_123 :
    m9t03_05b_odBoxOk 6
      ⟨483, 499, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_124 :
    m9t03_05b_odBoxOk 6
      ⟨499, 515, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_125 :
    m9t03_05b_odBoxOk 6
      ⟨515, 531, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_126 :
    m9t03_05b_odBoxOk 6
      ⟨531, 547, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_127 :
    m9t03_05b_odBoxOk 6
      ⟨547, 563, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_128 :
    m9t03_05b_odBoxOk 6
      ⟨563, 579, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_129 :
    m9t03_05b_odBoxOk 6
      ⟨579, 595, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_130 :
    m9t03_05b_odBoxOk 6
      ⟨595, 611, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_131 :
    m9t03_05b_odBoxOk 6
      ⟨611, 643, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_132 :
    m9t03_05b_odBoxOk 6
      ⟨643, 675, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_133 :
    m9t03_05b_odBoxOk 6
      ⟨675, 707, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_134 :
    m9t03_05b_odBoxOk 6
      ⟨1414, 1475, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_135 :
    m9t03_05b_odBoxOk 6
      ⟨1475, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_05b_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_05b_pPos m9t03_05b_pNeg m9t03_05b_pPosCol m9t03_05b_pNegCol
      1033 1034 2777 2778 2000 6
      48 1
      91 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_05b_pPos m9t03_05b_pNeg m9t03_05b_pPosCol m9t03_05b_pNegCol
      1033 1034 2777 2778 2000 6
      48 1
      7 1 (m9t03_05b_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_59 <|
  hr
private theorem m9t03_05b_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_05b_pPos m9t03_05b_pNeg m9t03_05b_pPosCol m9t03_05b_pNegCol
      1033 1034 2777 2778 2000 6
      48 1
      435 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_05b_pPos m9t03_05b_pNeg m9t03_05b_pPosCol m9t03_05b_pNegCol
      1033 1034 2777 2778 2000 6
      48 1
      91 8 (m9t03_05b_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_119 <|
  hr
private theorem m9t03_05b_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_05b_pPos m9t03_05b_pNeg m9t03_05b_pPosCol m9t03_05b_pNegCol
      1033 1034 2777 2778 2000 6
      48 1
      435 16 m9t03_05b_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_05b_od6_135 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t03_05b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_05b_pPos m9t03_05b_pNeg m9t03_05b_pPosCol m9t03_05b_pNegCol
      1033 1034 2777 2778 2000 6
      48 1
      7 1 m9t03_05b_od6_boxes = true :=
  m9t03_05b_od6_ok_s0 <|
  m9t03_05b_od6_ok_s1 <|
  m9t03_05b_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
