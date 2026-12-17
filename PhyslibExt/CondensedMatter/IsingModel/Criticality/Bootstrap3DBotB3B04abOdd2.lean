/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B04abCore

/-!
# Mixed Odd Chunk 2 for `[0.517,0.5184]x[1.2855,1.287]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3b_04ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_04ab_od2_0 :
    b3b_04ab_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_1 :
    b3b_04ab_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_2 :
    b3b_04ab_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_3 :
    b3b_04ab_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_4 :
    b3b_04ab_odBoxOk 2
      ⟨104, 105, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_5 :
    b3b_04ab_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_6 :
    b3b_04ab_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_7 :
    b3b_04ab_odBoxOk 2
      ⟨107, 108, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_8 :
    b3b_04ab_odBoxOk 2
      ⟨108, 109, 32, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_9 :
    b3b_04ab_odBoxOk 2
      ⟨218, 219, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_10 :
    b3b_04ab_odBoxOk 2
      ⟨219, 220, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_11 :
    b3b_04ab_odBoxOk 2
      ⟨220, 221, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_12 :
    b3b_04ab_odBoxOk 2
      ⟨221, 222, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_13 :
    b3b_04ab_odBoxOk 2
      ⟨222, 223, 64, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_14 :
    b3b_04ab_odBoxOk 2
      ⟨223, 224, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_15 :
    b3b_04ab_odBoxOk 2
      ⟨448, 449, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_16 :
    b3b_04ab_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_17 :
    b3b_04ab_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_18 :
    b3b_04ab_odBoxOk 2
      ⟨451, 452, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_19 :
    b3b_04ab_odBoxOk 2
      ⟨226, 227, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_20 :
    b3b_04ab_odBoxOk 2
      ⟨227, 228, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_21 :
    b3b_04ab_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_22 :
    b3b_04ab_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_23 :
    b3b_04ab_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_24 :
    b3b_04ab_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_25 :
    b3b_04ab_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_26 :
    b3b_04ab_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_27 :
    b3b_04ab_odBoxOk 2
      ⟨117, 118, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_28 :
    b3b_04ab_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_29 :
    b3b_04ab_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_30 :
    b3b_04ab_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_31 :
    b3b_04ab_odBoxOk 2
      ⟨121, 122, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_32 :
    b3b_04ab_odBoxOk 2
      ⟨122, 123, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_33 :
    b3b_04ab_odBoxOk 2
      ⟨123, 124, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_34 :
    b3b_04ab_odBoxOk 2
      ⟨124, 125, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_35 :
    b3b_04ab_odBoxOk 2
      ⟨125, 126, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_36 :
    b3b_04ab_odBoxOk 2
      ⟨126, 127, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_37 :
    b3b_04ab_odBoxOk 2
      ⟨127, 128, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_38 :
    b3b_04ab_odBoxOk 2
      ⟨128, 129, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_39 :
    b3b_04ab_odBoxOk 2
      ⟨129, 130, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_40 :
    b3b_04ab_odBoxOk 2
      ⟨130, 131, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_41 :
    b3b_04ab_odBoxOk 2
      ⟨131, 132, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_42 :
    b3b_04ab_odBoxOk 2
      ⟨132, 133, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_43 :
    b3b_04ab_odBoxOk 2
      ⟨133, 134, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_44 :
    b3b_04ab_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_45 :
    b3b_04ab_odBoxOk 2
      ⟨135, 136, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_46 :
    b3b_04ab_odBoxOk 2
      ⟨136, 137, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_47 :
    b3b_04ab_odBoxOk 2
      ⟨137, 138, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_48 :
    b3b_04ab_odBoxOk 2
      ⟨138, 139, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_49 :
    b3b_04ab_odBoxOk 2
      ⟨139, 140, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_50 :
    b3b_04ab_odBoxOk 2
      ⟨140, 141, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_51 :
    b3b_04ab_odBoxOk 2
      ⟨141, 142, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_52 :
    b3b_04ab_odBoxOk 2
      ⟨142, 143, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_53 :
    b3b_04ab_odBoxOk 2
      ⟨143, 144, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_54 :
    b3b_04ab_odBoxOk 2
      ⟨144, 145, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_55 :
    b3b_04ab_odBoxOk 2
      ⟨145, 146, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_56 :
    b3b_04ab_odBoxOk 2
      ⟨146, 147, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_57 :
    b3b_04ab_odBoxOk 2
      ⟨147, 148, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_58 :
    b3b_04ab_odBoxOk 2
      ⟨148, 149, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_59 :
    b3b_04ab_odBoxOk 2
      ⟨149, 150, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_60 :
    b3b_04ab_odBoxOk 2
      ⟨150, 151, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_61 :
    b3b_04ab_odBoxOk 2
      ⟨151, 152, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_62 :
    b3b_04ab_odBoxOk 2
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_63 :
    b3b_04ab_odBoxOk 2
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_64 :
    b3b_04ab_odBoxOk 2
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_65 :
    b3b_04ab_odBoxOk 2
      ⟨155, 156, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_66 :
    b3b_04ab_odBoxOk 2
      ⟨78, 79, 16, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_67 :
    b3b_04ab_odBoxOk 2
      ⟨79, 80, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_68 :
    b3b_04ab_odBoxOk 2
      ⟨80, 81, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_69 :
    b3b_04ab_odBoxOk 2
      ⟨81, 82, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_70 :
    b3b_04ab_odBoxOk 2
      ⟨82, 83, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_71 :
    b3b_04ab_odBoxOk 2
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_72 :
    b3b_04ab_odBoxOk 2
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_73 :
    b3b_04ab_odBoxOk 2
      ⟨85, 86, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_74 :
    b3b_04ab_odBoxOk 2
      ⟨86, 87, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_75 :
    b3b_04ab_odBoxOk 2
      ⟨87, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_76 :
    b3b_04ab_odBoxOk 2
      ⟨89, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_77 :
    b3b_04ab_odBoxOk 2
      ⟨91, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_78 :
    b3b_04ab_odBoxOk 2
      ⟨93, 95, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_79 :
    b3b_04ab_odBoxOk 2
      ⟨95, 97, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_80 :
    b3b_04ab_odBoxOk 2
      ⟨97, 99, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_81 :
    b3b_04ab_odBoxOk 2
      ⟨99, 101, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_82 :
    b3b_04ab_odBoxOk 2
      ⟨101, 103, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_83 :
    b3b_04ab_odBoxOk 2
      ⟨103, 105, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_84 :
    b3b_04ab_odBoxOk 2
      ⟨105, 107, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_85 :
    b3b_04ab_odBoxOk 2
      ⟨107, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_86 :
    b3b_04ab_odBoxOk 2
      ⟨111, 115, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_87 :
    b3b_04ab_odBoxOk 2
      ⟨115, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_88 :
    b3b_04ab_odBoxOk 2
      ⟨119, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_89 :
    b3b_04ab_odBoxOk 2
      ⟨123, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_90 :
    b3b_04ab_odBoxOk 2
      ⟨127, 131, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_91 :
    b3b_04ab_odBoxOk 2
      ⟨131, 135, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_92 :
    b3b_04ab_odBoxOk 2
      ⟨135, 139, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_93 :
    b3b_04ab_odBoxOk 2
      ⟨139, 143, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_94 :
    b3b_04ab_odBoxOk 2
      ⟨143, 147, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_95 :
    b3b_04ab_odBoxOk 2
      ⟨147, 151, 16, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_96 :
    b3b_04ab_odBoxOk 2
      ⟨151, 155, 16, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_97 :
    b3b_04ab_odBoxOk 2
      ⟨155, 163, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_98 :
    b3b_04ab_odBoxOk 2
      ⟨163, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_99 :
    b3b_04ab_odBoxOk 2
      ⟨171, 179, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_100 :
    b3b_04ab_odBoxOk 2
      ⟨179, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_101 :
    b3b_04ab_odBoxOk 2
      ⟨187, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_102 :
    b3b_04ab_odBoxOk 2
      ⟨195, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_103 :
    b3b_04ab_odBoxOk 2
      ⟨203, 211, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_104 :
    b3b_04ab_odBoxOk 2
      ⟨211, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_105 :
    b3b_04ab_odBoxOk 2
      ⟨219, 227, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_106 :
    b3b_04ab_odBoxOk 2
      ⟨227, 235, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_107 :
    b3b_04ab_odBoxOk 2
      ⟨235, 243, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_108 :
    b3b_04ab_odBoxOk 2
      ⟨243, 259, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_109 :
    b3b_04ab_odBoxOk 2
      ⟨259, 275, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_110 :
    b3b_04ab_odBoxOk 2
      ⟨275, 291, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_111 :
    b3b_04ab_odBoxOk 2
      ⟨291, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_112 :
    b3b_04ab_odBoxOk 2
      ⟨307, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_113 :
    b3b_04ab_odBoxOk 2
      ⟨323, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_114 :
    b3b_04ab_odBoxOk 2
      ⟨339, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_115 :
    b3b_04ab_odBoxOk 2
      ⟨355, 371, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_116 :
    b3b_04ab_odBoxOk 2
      ⟨371, 403, 16, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_117 :
    b3b_04ab_odBoxOk 2
      ⟨403, 435, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_118 :
    b3b_04ab_odBoxOk 2
      ⟨435, 467, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_119 :
    b3b_04ab_odBoxOk 2
      ⟨467, 499, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_120 :
    b3b_04ab_odBoxOk 2
      ⟨499, 531, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_121 :
    b3b_04ab_odBoxOk 2
      ⟨531, 563, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_122 :
    b3b_04ab_odBoxOk 2
      ⟨563, 595, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_123 :
    b3b_04ab_odBoxOk 2
      ⟨595, 627, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_124 :
    b3b_04ab_odBoxOk 2
      ⟨627, 691, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_125 :
    b3b_04ab_odBoxOk 2
      ⟨691, 755, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_126 :
    b3b_04ab_odBoxOk 2
      ⟨755, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_04ab_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_04ab_pPos b3b_04ab_pNeg b3b_04ab_pPosCol b3b_04ab_pNegCol
      5170 5184 12855 12870 10000 2
      48 1
      150 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_04ab_pPos b3b_04ab_pNeg b3b_04ab_pPosCol b3b_04ab_pNegCol
      5170 5184 12855 12870 10000 2
      48 1
      3 1 (b3b_04ab_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_59 <|
  hr
private theorem b3b_04ab_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_04ab_pPos b3b_04ab_pNeg b3b_04ab_pPosCol b3b_04ab_pNegCol
      5170 5184 12855 12870 10000 2
      48 1
      499 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_04ab_pPos b3b_04ab_pNeg b3b_04ab_pPosCol b3b_04ab_pNegCol
      5170 5184 12855 12870 10000 2
      48 1
      150 32 (b3b_04ab_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_119 <|
  hr
private theorem b3b_04ab_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_04ab_pPos b3b_04ab_pNeg b3b_04ab_pPosCol b3b_04ab_pNegCol
      5170 5184 12855 12870 10000 2
      48 1
      499 16 b3b_04ab_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_04ab_od2_126 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_04ab_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_04ab_pPos b3b_04ab_pNeg b3b_04ab_pPosCol b3b_04ab_pNegCol
      5170 5184 12855 12870 10000 2
      48 1
      3 1 b3b_04ab_od2_boxes = true :=
  b3b_04ab_od2_ok_s0 <|
  b3b_04ab_od2_ok_s1 <|
  b3b_04ab_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
