/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4CZ00Core

/-!
# Mixed Odd Chunk 1 for `[0.51735,0.5177]x[1.399,1.3991]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b6r4cz_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4cz_00_od1_0 :
    b6r4cz_00_odBoxOk 1
      ⟨32, 33, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_1 :
    b6r4cz_00_odBoxOk 1
      ⟨33, 34, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_2 :
    b6r4cz_00_odBoxOk 1
      ⟨34, 35, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_3 :
    b6r4cz_00_odBoxOk 1
      ⟨35, 37, 16, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_4 :
    b6r4cz_00_odBoxOk 1
      ⟨37, 39, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_5 :
    b6r4cz_00_odBoxOk 1
      ⟨39, 41, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_6 :
    b6r4cz_00_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_7 :
    b6r4cz_00_odBoxOk 1
      ⟨42, 43, 16, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_8 :
    b6r4cz_00_odBoxOk 1
      ⟨43, 44, 16, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_9 :
    b6r4cz_00_odBoxOk 1
      ⟨22, 23, 8, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_10 :
    b6r4cz_00_odBoxOk 1
      ⟨23, 24, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_11 :
    b6r4cz_00_odBoxOk 1
      ⟨24, 25, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_12 :
    b6r4cz_00_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_13 :
    b6r4cz_00_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_14 :
    b6r4cz_00_odBoxOk 1
      ⟨27, 28, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_15 :
    b6r4cz_00_odBoxOk 1
      ⟨28, 29, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_16 :
    b6r4cz_00_odBoxOk 1
      ⟨29, 30, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_17 :
    b6r4cz_00_odBoxOk 1
      ⟨30, 31, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_18 :
    b6r4cz_00_odBoxOk 1
      ⟨31, 32, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_19 :
    b6r4cz_00_odBoxOk 1
      ⟨32, 33, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_20 :
    b6r4cz_00_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_21 :
    b6r4cz_00_odBoxOk 1
      ⟨34, 35, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_22 :
    b6r4cz_00_odBoxOk 1
      ⟨35, 36, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_23 :
    b6r4cz_00_odBoxOk 1
      ⟨36, 37, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_24 :
    b6r4cz_00_odBoxOk 1
      ⟨37, 38, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_25 :
    b6r4cz_00_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_26 :
    b6r4cz_00_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_27 :
    b6r4cz_00_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_28 :
    b6r4cz_00_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_29 :
    b6r4cz_00_odBoxOk 1
      ⟨42, 43, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_30 :
    b6r4cz_00_odBoxOk 1
      ⟨43, 44, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_31 :
    b6r4cz_00_odBoxOk 1
      ⟨44, 45, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_32 :
    b6r4cz_00_odBoxOk 1
      ⟨45, 46, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_33 :
    b6r4cz_00_odBoxOk 1
      ⟨46, 47, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_34 :
    b6r4cz_00_odBoxOk 1
      ⟨47, 48, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_35 :
    b6r4cz_00_odBoxOk 1
      ⟨48, 49, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_36 :
    b6r4cz_00_odBoxOk 1
      ⟨49, 50, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_37 :
    b6r4cz_00_odBoxOk 1
      ⟨50, 51, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_38 :
    b6r4cz_00_odBoxOk 1
      ⟨51, 52, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_39 :
    b6r4cz_00_odBoxOk 1
      ⟨52, 53, 8, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_40 :
    b6r4cz_00_odBoxOk 1
      ⟨53, 54, 8, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_41 :
    b6r4cz_00_odBoxOk 1
      ⟨54, 55, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_42 :
    b6r4cz_00_odBoxOk 1
      ⟨55, 56, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_43 :
    b6r4cz_00_odBoxOk 1
      ⟨56, 57, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_44 :
    b6r4cz_00_odBoxOk 1
      ⟨57, 58, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_45 :
    b6r4cz_00_odBoxOk 1
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_46 :
    b6r4cz_00_odBoxOk 1
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_47 :
    b6r4cz_00_odBoxOk 1
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_48 :
    b6r4cz_00_odBoxOk 1
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_49 :
    b6r4cz_00_odBoxOk 1
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_50 :
    b6r4cz_00_odBoxOk 1
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_51 :
    b6r4cz_00_odBoxOk 1
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_52 :
    b6r4cz_00_odBoxOk 1
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_53 :
    b6r4cz_00_odBoxOk 1
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_54 :
    b6r4cz_00_odBoxOk 1
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_55 :
    b6r4cz_00_odBoxOk 1
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_56 :
    b6r4cz_00_odBoxOk 1
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_57 :
    b6r4cz_00_odBoxOk 1
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_58 :
    b6r4cz_00_odBoxOk 1
      ⟨71, 72, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_59 :
    b6r4cz_00_odBoxOk 1
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_60 :
    b6r4cz_00_odBoxOk 1
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_61 :
    b6r4cz_00_odBoxOk 1
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_62 :
    b6r4cz_00_odBoxOk 1
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_63 :
    b6r4cz_00_odBoxOk 1
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_64 :
    b6r4cz_00_odBoxOk 1
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_65 :
    b6r4cz_00_odBoxOk 1
      ⟨150, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_66 :
    b6r4cz_00_odBoxOk 1
      ⟨151, 152, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_67 :
    b6r4cz_00_odBoxOk 1
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_68 :
    b6r4cz_00_odBoxOk 1
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_69 :
    b6r4cz_00_odBoxOk 1
      ⟨154, 155, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_70 :
    b6r4cz_00_odBoxOk 1
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_71 :
    b6r4cz_00_odBoxOk 1
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_72 :
    b6r4cz_00_odBoxOk 1
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_73 :
    b6r4cz_00_odBoxOk 1
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_74 :
    b6r4cz_00_odBoxOk 1
      ⟨314, 315, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_75 :
    b6r4cz_00_odBoxOk 1
      ⟨315, 316, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_76 :
    b6r4cz_00_odBoxOk 1
      ⟨316, 317, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_77 :
    b6r4cz_00_odBoxOk 1
      ⟨317, 318, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_78 :
    b6r4cz_00_odBoxOk 1
      ⟨318, 319, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_79 :
    b6r4cz_00_odBoxOk 1
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_80 :
    b6r4cz_00_odBoxOk 1
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_81 :
    b6r4cz_00_odBoxOk 1
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_82 :
    b6r4cz_00_odBoxOk 1
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_83 :
    b6r4cz_00_odBoxOk 1
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_84 :
    b6r4cz_00_odBoxOk 1
      ⟨324, 325, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_85 :
    b6r4cz_00_odBoxOk 1
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_86 :
    b6r4cz_00_odBoxOk 1
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_87 :
    b6r4cz_00_odBoxOk 1
      ⟨327, 328, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_88 :
    b6r4cz_00_odBoxOk 1
      ⟨328, 329, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_89 :
    b6r4cz_00_odBoxOk 1
      ⟨329, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_90 :
    b6r4cz_00_odBoxOk 1
      ⟨331, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_91 :
    b6r4cz_00_odBoxOk 1
      ⟨333, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_92 :
    b6r4cz_00_odBoxOk 1
      ⟨335, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_93 :
    b6r4cz_00_odBoxOk 1
      ⟨337, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_94 :
    b6r4cz_00_odBoxOk 1
      ⟨339, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_95 :
    b6r4cz_00_odBoxOk 1
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_96 :
    b6r4cz_00_odBoxOk 1
      ⟨343, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_97 :
    b6r4cz_00_odBoxOk 1
      ⟨345, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_98 :
    b6r4cz_00_odBoxOk 1
      ⟨347, 351, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_99 :
    b6r4cz_00_odBoxOk 1
      ⟨351, 355, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_100 :
    b6r4cz_00_odBoxOk 1
      ⟨355, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_101 :
    b6r4cz_00_odBoxOk 1
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_102 :
    b6r4cz_00_odBoxOk 1
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_103 :
    b6r4cz_00_odBoxOk 1
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_104 :
    b6r4cz_00_odBoxOk 1
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_105 :
    b6r4cz_00_odBoxOk 1
      ⟨375, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_106 :
    b6r4cz_00_odBoxOk 1
      ⟨379, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_107 :
    b6r4cz_00_odBoxOk 1
      ⟨383, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_108 :
    b6r4cz_00_odBoxOk 1
      ⟨387, 391, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_109 :
    b6r4cz_00_odBoxOk 1
      ⟨391, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_110 :
    b6r4cz_00_odBoxOk 1
      ⟨395, 403, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_111 :
    b6r4cz_00_odBoxOk 1
      ⟨403, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_112 :
    b6r4cz_00_odBoxOk 1
      ⟨411, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_113 :
    b6r4cz_00_odBoxOk 1
      ⟨419, 427, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_114 :
    b6r4cz_00_odBoxOk 1
      ⟨427, 435, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_115 :
    b6r4cz_00_odBoxOk 1
      ⟨435, 443, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_116 :
    b6r4cz_00_odBoxOk 1
      ⟨443, 451, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_117 :
    b6r4cz_00_odBoxOk 1
      ⟨451, 459, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_118 :
    b6r4cz_00_odBoxOk 1
      ⟨459, 467, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_119 :
    b6r4cz_00_odBoxOk 1
      ⟨467, 475, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_120 :
    b6r4cz_00_odBoxOk 1
      ⟨475, 483, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_121 :
    b6r4cz_00_odBoxOk 1
      ⟨483, 491, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_122 :
    b6r4cz_00_odBoxOk 1
      ⟨491, 499, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_123 :
    b6r4cz_00_odBoxOk 1
      ⟨499, 507, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_124 :
    b6r4cz_00_odBoxOk 1
      ⟨507, 523, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_125 :
    b6r4cz_00_odBoxOk 1
      ⟨523, 539, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_126 :
    b6r4cz_00_odBoxOk 1
      ⟨539, 555, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_127 :
    b6r4cz_00_odBoxOk 1
      ⟨555, 571, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_128 :
    b6r4cz_00_odBoxOk 1
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_129 :
    b6r4cz_00_odBoxOk 1
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_130 :
    b6r4cz_00_odBoxOk 1
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_131 :
    b6r4cz_00_odBoxOk 1
      ⟨619, 635, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_132 :
    b6r4cz_00_odBoxOk 1
      ⟨635, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_133 :
    b6r4cz_00_odBoxOk 1
      ⟨651, 667, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_134 :
    b6r4cz_00_odBoxOk 1
      ⟨667, 683, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_135 :
    b6r4cz_00_odBoxOk 1
      ⟨683, 699, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_136 :
    b6r4cz_00_odBoxOk 1
      ⟨699, 715, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_137 :
    b6r4cz_00_odBoxOk 1
      ⟨715, 731, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_138 :
    b6r4cz_00_odBoxOk 1
      ⟨731, 747, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_139 :
    b6r4cz_00_odBoxOk 1
      ⟨747, 763, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_140 :
    b6r4cz_00_odBoxOk 1
      ⟨763, 795, 32, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_141 :
    b6r4cz_00_odBoxOk 1
      ⟨795, 827, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_142 :
    b6r4cz_00_odBoxOk 1
      ⟨827, 859, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_143 :
    b6r4cz_00_odBoxOk 1
      ⟨859, 891, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_144 :
    b6r4cz_00_odBoxOk 1
      ⟨891, 923, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_145 :
    b6r4cz_00_odBoxOk 1
      ⟨923, 955, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_146 :
    b6r4cz_00_odBoxOk 1
      ⟨955, 987, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_147 :
    b6r4cz_00_odBoxOk 1
      ⟨987, 1019, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_148 :
    b6r4cz_00_odBoxOk 1
      ⟨1019, 1051, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_149 :
    b6r4cz_00_odBoxOk 1
      ⟨1051, 1083, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_150 :
    b6r4cz_00_odBoxOk 1
      ⟨1083, 1115, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_151 :
    b6r4cz_00_odBoxOk 1
      ⟨1115, 1147, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_152 :
    b6r4cz_00_odBoxOk 1
      ⟨1147, 1179, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_153 :
    b6r4cz_00_odBoxOk 1
      ⟨1179, 1211, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_154 :
    b6r4cz_00_odBoxOk 1
      ⟨1211, 1243, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_155 :
    b6r4cz_00_odBoxOk 1
      ⟨1243, 1275, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_156 :
    b6r4cz_00_odBoxOk 1
      ⟨1275, 1307, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_157 :
    b6r4cz_00_odBoxOk 1
      ⟨1307, 1339, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_158 :
    b6r4cz_00_odBoxOk 1
      ⟨1339, 1403, 32, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_159 :
    b6r4cz_00_odBoxOk 1
      ⟨1403, 1467, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_160 :
    b6r4cz_00_odBoxOk 1
      ⟨1467, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 1
      48 1
      145 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 1
      48 1
      2 1 (b6r4cz_00_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_59 <|
  hr
private theorem b6r4cz_00_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 1
      48 1
      475 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 1
      48 1
      145 16 (b6r4cz_00_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_119 <|
  hr
private theorem b6r4cz_00_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 1
      48 1
      475 32 b6r4cz_00_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_od1_160 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4cz_00_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_pPos b6r4cz_00_pNeg b6r4cz_00_pPosCol b6r4cz_00_pNegCol
      10347 10354 27980 27982 20000 1
      48 1
      2 1 b6r4cz_00_od1_boxes = true :=
  b6r4cz_00_od1_ok_s0 <|
  b6r4cz_00_od1_ok_s1 <|
  b6r4cz_00_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
