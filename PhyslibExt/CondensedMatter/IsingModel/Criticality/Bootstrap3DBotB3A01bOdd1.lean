/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A01bCore

/-!
# Mixed Odd Chunk 1 for `[0.517,0.5184]x[1.209,1.212]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b3a_01b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_01b_od1_0 :
    b3a_01b_odBoxOk 1
      ⟨64, 65, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_1 :
    b3a_01b_odBoxOk 1
      ⟨65, 66, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_2 :
    b3a_01b_odBoxOk 1
      ⟨66, 67, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_3 :
    b3a_01b_odBoxOk 1
      ⟨67, 68, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_4 :
    b3a_01b_odBoxOk 1
      ⟨68, 69, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_5 :
    b3a_01b_odBoxOk 1
      ⟨69, 71, 32, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_6 :
    b3a_01b_odBoxOk 1
      ⟨71, 73, 32, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_7 :
    b3a_01b_odBoxOk 1
      ⟨73, 75, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_8 :
    b3a_01b_odBoxOk 1
      ⟨75, 77, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_9 :
    b3a_01b_odBoxOk 1
      ⟨77, 79, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_10 :
    b3a_01b_odBoxOk 1
      ⟨79, 81, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_11 :
    b3a_01b_odBoxOk 1
      ⟨81, 82, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_12 :
    b3a_01b_odBoxOk 1
      ⟨41, 42, 16, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_13 :
    b3a_01b_odBoxOk 1
      ⟨42, 43, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_14 :
    b3a_01b_odBoxOk 1
      ⟨43, 44, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_15 :
    b3a_01b_odBoxOk 1
      ⟨44, 45, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_16 :
    b3a_01b_odBoxOk 1
      ⟨45, 46, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_17 :
    b3a_01b_odBoxOk 1
      ⟨46, 47, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_18 :
    b3a_01b_odBoxOk 1
      ⟨47, 48, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_19 :
    b3a_01b_odBoxOk 1
      ⟨48, 49, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_20 :
    b3a_01b_odBoxOk 1
      ⟨49, 50, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_21 :
    b3a_01b_odBoxOk 1
      ⟨50, 51, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_22 :
    b3a_01b_odBoxOk 1
      ⟨51, 52, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_23 :
    b3a_01b_odBoxOk 1
      ⟨52, 53, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_24 :
    b3a_01b_odBoxOk 1
      ⟨53, 54, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_25 :
    b3a_01b_odBoxOk 1
      ⟨27, 28, 8, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_26 :
    b3a_01b_odBoxOk 1
      ⟨28, 29, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_27 :
    b3a_01b_odBoxOk 1
      ⟨29, 30, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_28 :
    b3a_01b_odBoxOk 1
      ⟨30, 31, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_29 :
    b3a_01b_odBoxOk 1
      ⟨31, 32, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_30 :
    b3a_01b_odBoxOk 1
      ⟨32, 33, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_31 :
    b3a_01b_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_32 :
    b3a_01b_odBoxOk 1
      ⟨34, 35, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_33 :
    b3a_01b_odBoxOk 1
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_34 :
    b3a_01b_odBoxOk 1
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_35 :
    b3a_01b_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_36 :
    b3a_01b_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_37 :
    b3a_01b_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_38 :
    b3a_01b_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_39 :
    b3a_01b_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_40 :
    b3a_01b_odBoxOk 1
      ⟨42, 43, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_41 :
    b3a_01b_odBoxOk 1
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_42 :
    b3a_01b_odBoxOk 1
      ⟨44, 45, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_43 :
    b3a_01b_odBoxOk 1
      ⟨45, 46, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_44 :
    b3a_01b_odBoxOk 1
      ⟨46, 47, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_45 :
    b3a_01b_odBoxOk 1
      ⟨47, 48, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_46 :
    b3a_01b_odBoxOk 1
      ⟨48, 49, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_47 :
    b3a_01b_odBoxOk 1
      ⟨49, 50, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_48 :
    b3a_01b_odBoxOk 1
      ⟨50, 51, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_49 :
    b3a_01b_odBoxOk 1
      ⟨51, 52, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_50 :
    b3a_01b_odBoxOk 1
      ⟨52, 53, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_51 :
    b3a_01b_odBoxOk 1
      ⟨53, 54, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_52 :
    b3a_01b_odBoxOk 1
      ⟨54, 55, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_53 :
    b3a_01b_odBoxOk 1
      ⟨55, 56, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_54 :
    b3a_01b_odBoxOk 1
      ⟨56, 57, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_55 :
    b3a_01b_odBoxOk 1
      ⟨57, 58, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_56 :
    b3a_01b_odBoxOk 1
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_57 :
    b3a_01b_odBoxOk 1
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_58 :
    b3a_01b_odBoxOk 1
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_59 :
    b3a_01b_odBoxOk 1
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_60 :
    b3a_01b_odBoxOk 1
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_61 :
    b3a_01b_odBoxOk 1
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_62 :
    b3a_01b_odBoxOk 1
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_63 :
    b3a_01b_odBoxOk 1
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_64 :
    b3a_01b_odBoxOk 1
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_65 :
    b3a_01b_odBoxOk 1
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_66 :
    b3a_01b_odBoxOk 1
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_67 :
    b3a_01b_odBoxOk 1
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_68 :
    b3a_01b_odBoxOk 1
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_69 :
    b3a_01b_odBoxOk 1
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_70 :
    b3a_01b_odBoxOk 1
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_71 :
    b3a_01b_odBoxOk 1
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_72 :
    b3a_01b_odBoxOk 1
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_73 :
    b3a_01b_odBoxOk 1
      ⟨75, 76, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_74 :
    b3a_01b_odBoxOk 1
      ⟨76, 77, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_75 :
    b3a_01b_odBoxOk 1
      ⟨77, 79, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_76 :
    b3a_01b_odBoxOk 1
      ⟨79, 81, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_77 :
    b3a_01b_odBoxOk 1
      ⟨81, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_78 :
    b3a_01b_odBoxOk 1
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_79 :
    b3a_01b_odBoxOk 1
      ⟨85, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_80 :
    b3a_01b_odBoxOk 1
      ⟨87, 89, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_81 :
    b3a_01b_odBoxOk 1
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_82 :
    b3a_01b_odBoxOk 1
      ⟨91, 93, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_83 :
    b3a_01b_odBoxOk 1
      ⟨93, 95, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_84 :
    b3a_01b_odBoxOk 1
      ⟨95, 97, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_85 :
    b3a_01b_odBoxOk 1
      ⟨97, 99, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_86 :
    b3a_01b_odBoxOk 1
      ⟨99, 103, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_87 :
    b3a_01b_odBoxOk 1
      ⟨103, 107, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_88 :
    b3a_01b_odBoxOk 1
      ⟨107, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_89 :
    b3a_01b_odBoxOk 1
      ⟨111, 115, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_90 :
    b3a_01b_odBoxOk 1
      ⟨115, 119, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_91 :
    b3a_01b_odBoxOk 1
      ⟨119, 123, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_92 :
    b3a_01b_odBoxOk 1
      ⟨123, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_93 :
    b3a_01b_odBoxOk 1
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_94 :
    b3a_01b_odBoxOk 1
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_95 :
    b3a_01b_odBoxOk 1
      ⟨135, 139, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_96 :
    b3a_01b_odBoxOk 1
      ⟨139, 143, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_97 :
    b3a_01b_odBoxOk 1
      ⟨143, 151, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_98 :
    b3a_01b_odBoxOk 1
      ⟨151, 159, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_99 :
    b3a_01b_odBoxOk 1
      ⟨159, 167, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_100 :
    b3a_01b_odBoxOk 1
      ⟨167, 175, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_101 :
    b3a_01b_odBoxOk 1
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_102 :
    b3a_01b_odBoxOk 1
      ⟨183, 191, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_103 :
    b3a_01b_odBoxOk 1
      ⟨191, 199, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_104 :
    b3a_01b_odBoxOk 1
      ⟨199, 207, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_105 :
    b3a_01b_odBoxOk 1
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_106 :
    b3a_01b_odBoxOk 1
      ⟨215, 223, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_107 :
    b3a_01b_odBoxOk 1
      ⟨223, 231, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_108 :
    b3a_01b_odBoxOk 1
      ⟨231, 247, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_109 :
    b3a_01b_odBoxOk 1
      ⟨247, 263, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_110 :
    b3a_01b_odBoxOk 1
      ⟨263, 279, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_111 :
    b3a_01b_odBoxOk 1
      ⟨279, 295, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_112 :
    b3a_01b_odBoxOk 1
      ⟨295, 311, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_113 :
    b3a_01b_odBoxOk 1
      ⟨311, 327, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_114 :
    b3a_01b_odBoxOk 1
      ⟨327, 343, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_115 :
    b3a_01b_odBoxOk 1
      ⟨343, 359, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_116 :
    b3a_01b_odBoxOk 1
      ⟨359, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01b_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_01b_pPos b3a_01b_pNeg b3a_01b_pPosCol b3a_01b_pNegCol
      2585 2592 6045 6060 5000 1
      48 1
      62 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_01b_pPos b3a_01b_pNeg b3a_01b_pPosCol b3a_01b_pNegCol
      2585 2592 6045 6060 5000 1
      48 1
      2 1 (b3a_01b_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_59 <|
  hr
private theorem b3a_01b_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_01b_pPos b3a_01b_pNeg b3a_01b_pPosCol b3a_01b_pNegCol
      2585 2592 6045 6060 5000 1
      48 1
      62 8 b3a_01b_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01b_od1_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_01b_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_01b_pPos b3a_01b_pNeg b3a_01b_pPosCol b3a_01b_pNegCol
      2585 2592 6045 6060 5000 1
      48 1
      2 1 b3a_01b_od1_boxes = true :=
  b3a_01b_od1_ok_s0 <|
  b3a_01b_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
