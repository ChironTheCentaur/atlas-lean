/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB00aCore

/-!
# Mixed Odd Chunk 3 for `[0.512,0.5135]x[1.36875,1.370625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7bbhb_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_00a_od3_0 :
    m7bbhb_00a_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_1 :
    m7bbhb_00a_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_2 :
    m7bbhb_00a_odBoxOk 3
      ⟨65, 66, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_3 :
    m7bbhb_00a_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_4 :
    m7bbhb_00a_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_5 :
    m7bbhb_00a_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_6 :
    m7bbhb_00a_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_7 :
    m7bbhb_00a_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_8 :
    m7bbhb_00a_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_9 :
    m7bbhb_00a_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_10 :
    m7bbhb_00a_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_11 :
    m7bbhb_00a_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_12 :
    m7bbhb_00a_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_13 :
    m7bbhb_00a_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_14 :
    m7bbhb_00a_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_15 :
    m7bbhb_00a_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_16 :
    m7bbhb_00a_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_17 :
    m7bbhb_00a_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_18 :
    m7bbhb_00a_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_19 :
    m7bbhb_00a_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_20 :
    m7bbhb_00a_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_21 :
    m7bbhb_00a_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_22 :
    m7bbhb_00a_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_23 :
    m7bbhb_00a_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_24 :
    m7bbhb_00a_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_25 :
    m7bbhb_00a_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_26 :
    m7bbhb_00a_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_27 :
    m7bbhb_00a_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_28 :
    m7bbhb_00a_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_29 :
    m7bbhb_00a_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_30 :
    m7bbhb_00a_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_31 :
    m7bbhb_00a_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_32 :
    m7bbhb_00a_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_33 :
    m7bbhb_00a_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_34 :
    m7bbhb_00a_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_35 :
    m7bbhb_00a_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_36 :
    m7bbhb_00a_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_37 :
    m7bbhb_00a_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_38 :
    m7bbhb_00a_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_39 :
    m7bbhb_00a_odBoxOk 3
      ⟨156, 157, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_40 :
    m7bbhb_00a_odBoxOk 3
      ⟨157, 158, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_41 :
    m7bbhb_00a_odBoxOk 3
      ⟨158, 159, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_42 :
    m7bbhb_00a_odBoxOk 3
      ⟨159, 160, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_43 :
    m7bbhb_00a_odBoxOk 3
      ⟨160, 161, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_44 :
    m7bbhb_00a_odBoxOk 3
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_45 :
    m7bbhb_00a_odBoxOk 3
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_46 :
    m7bbhb_00a_odBoxOk 3
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_47 :
    m7bbhb_00a_odBoxOk 3
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_48 :
    m7bbhb_00a_odBoxOk 3
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_49 :
    m7bbhb_00a_odBoxOk 3
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_50 :
    m7bbhb_00a_odBoxOk 3
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_51 :
    m7bbhb_00a_odBoxOk 3
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_52 :
    m7bbhb_00a_odBoxOk 3
      ⟨169, 170, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_53 :
    m7bbhb_00a_odBoxOk 3
      ⟨85, 86, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_54 :
    m7bbhb_00a_odBoxOk 3
      ⟨86, 87, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_55 :
    m7bbhb_00a_odBoxOk 3
      ⟨87, 88, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_56 :
    m7bbhb_00a_odBoxOk 3
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_57 :
    m7bbhb_00a_odBoxOk 3
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_58 :
    m7bbhb_00a_odBoxOk 3
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_59 :
    m7bbhb_00a_odBoxOk 3
      ⟨91, 92, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_60 :
    m7bbhb_00a_odBoxOk 3
      ⟨92, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_61 :
    m7bbhb_00a_odBoxOk 3
      ⟨93, 94, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_62 :
    m7bbhb_00a_odBoxOk 3
      ⟨47, 48, 8, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_63 :
    m7bbhb_00a_odBoxOk 3
      ⟨48, 49, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_64 :
    m7bbhb_00a_odBoxOk 3
      ⟨49, 50, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_65 :
    m7bbhb_00a_odBoxOk 3
      ⟨50, 51, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_66 :
    m7bbhb_00a_odBoxOk 3
      ⟨51, 52, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_67 :
    m7bbhb_00a_odBoxOk 3
      ⟨52, 53, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_68 :
    m7bbhb_00a_odBoxOk 3
      ⟨53, 54, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_69 :
    m7bbhb_00a_odBoxOk 3
      ⟨54, 55, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_70 :
    m7bbhb_00a_odBoxOk 3
      ⟨55, 56, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_71 :
    m7bbhb_00a_odBoxOk 3
      ⟨28, 29, 4, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_72 :
    m7bbhb_00a_odBoxOk 3
      ⟨29, 30, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_73 :
    m7bbhb_00a_odBoxOk 3
      ⟨30, 31, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_74 :
    m7bbhb_00a_odBoxOk 3
      ⟨31, 32, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_75 :
    m7bbhb_00a_odBoxOk 3
      ⟨32, 33, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_76 :
    m7bbhb_00a_odBoxOk 3
      ⟨33, 34, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_77 :
    m7bbhb_00a_odBoxOk 3
      ⟨34, 35, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_78 :
    m7bbhb_00a_odBoxOk 3
      ⟨35, 36, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_79 :
    m7bbhb_00a_odBoxOk 3
      ⟨36, 37, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_80 :
    m7bbhb_00a_odBoxOk 3
      ⟨37, 38, 4, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_81 :
    m7bbhb_00a_odBoxOk 3
      ⟨38, 39, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_82 :
    m7bbhb_00a_odBoxOk 3
      ⟨39, 40, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_83 :
    m7bbhb_00a_odBoxOk 3
      ⟨20, 21, 2, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_84 :
    m7bbhb_00a_odBoxOk 3
      ⟨21, 22, 2, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_85 :
    m7bbhb_00a_odBoxOk 3
      ⟨22, 23, 2, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_86 :
    m7bbhb_00a_odBoxOk 3
      ⟨23, 24, 2, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_87 :
    m7bbhb_00a_odBoxOk 3
      ⟨24, 25, 2, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_88 :
    m7bbhb_00a_odBoxOk 3
      ⟨25, 26, 2, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_89 :
    m7bbhb_00a_odBoxOk 3
      ⟨26, 27, 2, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_90 :
    m7bbhb_00a_odBoxOk 3
      ⟨27, 28, 2, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_91 :
    m7bbhb_00a_odBoxOk 3
      ⟨28, 29, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_92 :
    m7bbhb_00a_odBoxOk 3
      ⟨29, 30, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_93 :
    m7bbhb_00a_odBoxOk 3
      ⟨30, 31, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_94 :
    m7bbhb_00a_odBoxOk 3
      ⟨31, 32, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_95 :
    m7bbhb_00a_odBoxOk 3
      ⟨32, 33, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_96 :
    m7bbhb_00a_odBoxOk 3
      ⟨33, 35, 2, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_97 :
    m7bbhb_00a_odBoxOk 3
      ⟨35, 37, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_98 :
    m7bbhb_00a_odBoxOk 3
      ⟨37, 39, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_99 :
    m7bbhb_00a_odBoxOk 3
      ⟨39, 41, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_100 :
    m7bbhb_00a_odBoxOk 3
      ⟨41, 43, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_101 :
    m7bbhb_00a_odBoxOk 3
      ⟨43, 45, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_102 :
    m7bbhb_00a_odBoxOk 3
      ⟨45, 47, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_103 :
    m7bbhb_00a_odBoxOk 3
      ⟨47, 49, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_104 :
    m7bbhb_00a_odBoxOk 3
      ⟨49, 51, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_105 :
    m7bbhb_00a_odBoxOk 3
      ⟨51, 53, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_106 :
    m7bbhb_00a_odBoxOk 3
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_107 :
    m7bbhb_00a_odBoxOk 3
      ⟨55, 59, 2, 21, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_108 :
    m7bbhb_00a_odBoxOk 3
      ⟨59, 63, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_109 :
    m7bbhb_00a_odBoxOk 3
      ⟨63, 67, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_110 :
    m7bbhb_00a_odBoxOk 3
      ⟨67, 71, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_111 :
    m7bbhb_00a_odBoxOk 3
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_112 :
    m7bbhb_00a_odBoxOk 3
      ⟨75, 79, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_113 :
    m7bbhb_00a_odBoxOk 3
      ⟨79, 83, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_114 :
    m7bbhb_00a_odBoxOk 3
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_115 :
    m7bbhb_00a_odBoxOk 3
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_116 :
    m7bbhb_00a_odBoxOk 3
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 3
      48 1
      92 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 3
      48 1
      4 1 (m7bbhb_00a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_59 <|
  hr
private theorem m7bbhb_00a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 3
      48 1
      92 16 m7bbhb_00a_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od3_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbhb_00a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 3
      48 1
      4 1 m7bbhb_00a_od3_boxes = true :=
  m7bbhb_00a_od3_ok_s0 <|
  m7bbhb_00a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
