/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C01bCore

/-!
# Mixed Odd Chunk 1 for `[0.517175,0.51735]x[1.3988,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b6r4c_01b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_01b_od1_0 :
    b6r4c_01b_odBoxOk 1
      ⟨32, 33, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_1 :
    b6r4c_01b_odBoxOk 1
      ⟨33, 34, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_2 :
    b6r4c_01b_odBoxOk 1
      ⟨34, 35, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_3 :
    b6r4c_01b_odBoxOk 1
      ⟨35, 37, 16, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_4 :
    b6r4c_01b_odBoxOk 1
      ⟨37, 39, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_5 :
    b6r4c_01b_odBoxOk 1
      ⟨39, 41, 16, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_6 :
    b6r4c_01b_odBoxOk 1
      ⟨41, 42, 16, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_7 :
    b6r4c_01b_odBoxOk 1
      ⟨42, 43, 16, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_8 :
    b6r4c_01b_odBoxOk 1
      ⟨43, 44, 16, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_9 :
    b6r4c_01b_odBoxOk 1
      ⟨22, 23, 8, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_10 :
    b6r4c_01b_odBoxOk 1
      ⟨23, 24, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_11 :
    b6r4c_01b_odBoxOk 1
      ⟨24, 25, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_12 :
    b6r4c_01b_odBoxOk 1
      ⟨25, 26, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_13 :
    b6r4c_01b_odBoxOk 1
      ⟨26, 27, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_14 :
    b6r4c_01b_odBoxOk 1
      ⟨27, 28, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_15 :
    b6r4c_01b_odBoxOk 1
      ⟨28, 29, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_16 :
    b6r4c_01b_odBoxOk 1
      ⟨29, 30, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_17 :
    b6r4c_01b_odBoxOk 1
      ⟨30, 31, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_18 :
    b6r4c_01b_odBoxOk 1
      ⟨31, 32, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_19 :
    b6r4c_01b_odBoxOk 1
      ⟨32, 33, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_20 :
    b6r4c_01b_odBoxOk 1
      ⟨33, 34, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_21 :
    b6r4c_01b_odBoxOk 1
      ⟨34, 35, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_22 :
    b6r4c_01b_odBoxOk 1
      ⟨35, 36, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_23 :
    b6r4c_01b_odBoxOk 1
      ⟨36, 37, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_24 :
    b6r4c_01b_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_25 :
    b6r4c_01b_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_26 :
    b6r4c_01b_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_27 :
    b6r4c_01b_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_28 :
    b6r4c_01b_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_29 :
    b6r4c_01b_odBoxOk 1
      ⟨42, 43, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_30 :
    b6r4c_01b_odBoxOk 1
      ⟨43, 44, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_31 :
    b6r4c_01b_odBoxOk 1
      ⟨44, 45, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_32 :
    b6r4c_01b_odBoxOk 1
      ⟨45, 46, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_33 :
    b6r4c_01b_odBoxOk 1
      ⟨46, 47, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_34 :
    b6r4c_01b_odBoxOk 1
      ⟨47, 48, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_35 :
    b6r4c_01b_odBoxOk 1
      ⟨48, 49, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_36 :
    b6r4c_01b_odBoxOk 1
      ⟨49, 50, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_37 :
    b6r4c_01b_odBoxOk 1
      ⟨50, 51, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_38 :
    b6r4c_01b_odBoxOk 1
      ⟨51, 52, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_39 :
    b6r4c_01b_odBoxOk 1
      ⟨52, 53, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_40 :
    b6r4c_01b_odBoxOk 1
      ⟨53, 54, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_41 :
    b6r4c_01b_odBoxOk 1
      ⟨54, 55, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_42 :
    b6r4c_01b_odBoxOk 1
      ⟨55, 56, 8, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_43 :
    b6r4c_01b_odBoxOk 1
      ⟨56, 57, 8, 41, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_44 :
    b6r4c_01b_odBoxOk 1
      ⟨57, 58, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_45 :
    b6r4c_01b_odBoxOk 1
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_46 :
    b6r4c_01b_odBoxOk 1
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_47 :
    b6r4c_01b_odBoxOk 1
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_48 :
    b6r4c_01b_odBoxOk 1
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_49 :
    b6r4c_01b_odBoxOk 1
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_50 :
    b6r4c_01b_odBoxOk 1
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_51 :
    b6r4c_01b_odBoxOk 1
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_52 :
    b6r4c_01b_odBoxOk 1
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_53 :
    b6r4c_01b_odBoxOk 1
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_54 :
    b6r4c_01b_odBoxOk 1
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_55 :
    b6r4c_01b_odBoxOk 1
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_56 :
    b6r4c_01b_odBoxOk 1
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_57 :
    b6r4c_01b_odBoxOk 1
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_58 :
    b6r4c_01b_odBoxOk 1
      ⟨71, 72, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_59 :
    b6r4c_01b_odBoxOk 1
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_60 :
    b6r4c_01b_odBoxOk 1
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_61 :
    b6r4c_01b_odBoxOk 1
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_62 :
    b6r4c_01b_odBoxOk 1
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_63 :
    b6r4c_01b_odBoxOk 1
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_64 :
    b6r4c_01b_odBoxOk 1
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_65 :
    b6r4c_01b_odBoxOk 1
      ⟨150, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_66 :
    b6r4c_01b_odBoxOk 1
      ⟨151, 152, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_67 :
    b6r4c_01b_odBoxOk 1
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_68 :
    b6r4c_01b_odBoxOk 1
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_69 :
    b6r4c_01b_odBoxOk 1
      ⟨154, 155, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_70 :
    b6r4c_01b_odBoxOk 1
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_71 :
    b6r4c_01b_odBoxOk 1
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_72 :
    b6r4c_01b_odBoxOk 1
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_73 :
    b6r4c_01b_odBoxOk 1
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_74 :
    b6r4c_01b_odBoxOk 1
      ⟨314, 315, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_75 :
    b6r4c_01b_odBoxOk 1
      ⟨315, 316, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_76 :
    b6r4c_01b_odBoxOk 1
      ⟨316, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_77 :
    b6r4c_01b_odBoxOk 1
      ⟨317, 318, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_78 :
    b6r4c_01b_odBoxOk 1
      ⟨318, 319, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_79 :
    b6r4c_01b_odBoxOk 1
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_80 :
    b6r4c_01b_odBoxOk 1
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_81 :
    b6r4c_01b_odBoxOk 1
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_82 :
    b6r4c_01b_odBoxOk 1
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_83 :
    b6r4c_01b_odBoxOk 1
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_84 :
    b6r4c_01b_odBoxOk 1
      ⟨324, 325, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_85 :
    b6r4c_01b_odBoxOk 1
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_86 :
    b6r4c_01b_odBoxOk 1
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_87 :
    b6r4c_01b_odBoxOk 1
      ⟨327, 328, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_88 :
    b6r4c_01b_odBoxOk 1
      ⟨164, 165, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_89 :
    b6r4c_01b_odBoxOk 1
      ⟨165, 166, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_90 :
    b6r4c_01b_odBoxOk 1
      ⟨166, 167, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_91 :
    b6r4c_01b_odBoxOk 1
      ⟨167, 168, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_92 :
    b6r4c_01b_odBoxOk 1
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_93 :
    b6r4c_01b_odBoxOk 1
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_94 :
    b6r4c_01b_odBoxOk 1
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_95 :
    b6r4c_01b_odBoxOk 1
      ⟨171, 172, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_96 :
    b6r4c_01b_odBoxOk 1
      ⟨172, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_97 :
    b6r4c_01b_odBoxOk 1
      ⟨173, 175, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_98 :
    b6r4c_01b_odBoxOk 1
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_99 :
    b6r4c_01b_odBoxOk 1
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_100 :
    b6r4c_01b_odBoxOk 1
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_101 :
    b6r4c_01b_odBoxOk 1
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_102 :
    b6r4c_01b_odBoxOk 1
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_103 :
    b6r4c_01b_odBoxOk 1
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_104 :
    b6r4c_01b_odBoxOk 1
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_105 :
    b6r4c_01b_odBoxOk 1
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_106 :
    b6r4c_01b_odBoxOk 1
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_107 :
    b6r4c_01b_odBoxOk 1
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_108 :
    b6r4c_01b_odBoxOk 1
      ⟨195, 197, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_109 :
    b6r4c_01b_odBoxOk 1
      ⟨197, 201, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_110 :
    b6r4c_01b_odBoxOk 1
      ⟨201, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_111 :
    b6r4c_01b_odBoxOk 1
      ⟨205, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_112 :
    b6r4c_01b_odBoxOk 1
      ⟨209, 213, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_113 :
    b6r4c_01b_odBoxOk 1
      ⟨213, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_114 :
    b6r4c_01b_odBoxOk 1
      ⟨217, 221, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_115 :
    b6r4c_01b_odBoxOk 1
      ⟨221, 225, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_116 :
    b6r4c_01b_odBoxOk 1
      ⟨225, 229, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_117 :
    b6r4c_01b_odBoxOk 1
      ⟨229, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_118 :
    b6r4c_01b_odBoxOk 1
      ⟨233, 237, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_119 :
    b6r4c_01b_odBoxOk 1
      ⟨237, 241, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_120 :
    b6r4c_01b_odBoxOk 1
      ⟨241, 245, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_121 :
    b6r4c_01b_odBoxOk 1
      ⟨245, 249, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_122 :
    b6r4c_01b_odBoxOk 1
      ⟨249, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_123 :
    b6r4c_01b_odBoxOk 1
      ⟨253, 261, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_124 :
    b6r4c_01b_odBoxOk 1
      ⟨261, 269, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_125 :
    b6r4c_01b_odBoxOk 1
      ⟨269, 277, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_126 :
    b6r4c_01b_odBoxOk 1
      ⟨277, 285, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_127 :
    b6r4c_01b_odBoxOk 1
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_128 :
    b6r4c_01b_odBoxOk 1
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_129 :
    b6r4c_01b_odBoxOk 1
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_130 :
    b6r4c_01b_odBoxOk 1
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_131 :
    b6r4c_01b_odBoxOk 1
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_132 :
    b6r4c_01b_odBoxOk 1
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_133 :
    b6r4c_01b_odBoxOk 1
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_134 :
    b6r4c_01b_odBoxOk 1
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_135 :
    b6r4c_01b_odBoxOk 1
      ⟨349, 357, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_136 :
    b6r4c_01b_odBoxOk 1
      ⟨357, 365, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_137 :
    b6r4c_01b_odBoxOk 1
      ⟨365, 373, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_138 :
    b6r4c_01b_odBoxOk 1
      ⟨373, 381, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_139 :
    b6r4c_01b_odBoxOk 1
      ⟨381, 389, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_140 :
    b6r4c_01b_odBoxOk 1
      ⟨389, 405, 16, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_141 :
    b6r4c_01b_odBoxOk 1
      ⟨405, 421, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_142 :
    b6r4c_01b_odBoxOk 1
      ⟨421, 437, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_143 :
    b6r4c_01b_odBoxOk 1
      ⟨437, 453, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_144 :
    b6r4c_01b_odBoxOk 1
      ⟨453, 469, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_145 :
    b6r4c_01b_odBoxOk 1
      ⟨469, 485, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_146 :
    b6r4c_01b_odBoxOk 1
      ⟨485, 501, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_147 :
    b6r4c_01b_odBoxOk 1
      ⟨501, 517, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_148 :
    b6r4c_01b_odBoxOk 1
      ⟨517, 533, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_149 :
    b6r4c_01b_odBoxOk 1
      ⟨533, 549, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_150 :
    b6r4c_01b_odBoxOk 1
      ⟨549, 565, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_151 :
    b6r4c_01b_odBoxOk 1
      ⟨565, 581, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_152 :
    b6r4c_01b_odBoxOk 1
      ⟨581, 597, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_153 :
    b6r4c_01b_odBoxOk 1
      ⟨597, 613, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_154 :
    b6r4c_01b_odBoxOk 1
      ⟨613, 629, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_155 :
    b6r4c_01b_odBoxOk 1
      ⟨629, 645, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_156 :
    b6r4c_01b_odBoxOk 1
      ⟨645, 661, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_157 :
    b6r4c_01b_odBoxOk 1
      ⟨661, 677, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_158 :
    b6r4c_01b_odBoxOk 1
      ⟨677, 709, 16, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_159 :
    b6r4c_01b_odBoxOk 1
      ⟨1418, 1477, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_160 :
    b6r4c_01b_odBoxOk 1
      ⟨1477, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01b_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 1
      48 1
      145 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 1
      48 1
      2 1 (b6r4c_01b_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_59 <|
  hr
private theorem b6r4c_01b_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 1
      48 1
      241 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 1
      48 1
      145 16 (b6r4c_01b_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_119 <|
  hr
private theorem b6r4c_01b_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 1
      48 1
      241 16 b6r4c_01b_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01b_od1_160 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4c_01b_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01b_pPos b6r4c_01b_pNeg b6r4c_01b_pPosCol b6r4c_01b_pNegCol
      20687 20694 55952 55960 40000 1
      48 1
      2 1 b6r4c_01b_od1_boxes = true :=
  b6r4c_01b_od1_ok_s0 <|
  b6r4c_01b_od1_ok_s1 <|
  b6r4c_01b_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
