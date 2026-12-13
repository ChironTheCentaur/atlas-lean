/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB02bCore

/-!
# Mixed Odd Chunk 4 for `[0.5155,0.516]x[1.369375,1.370937]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aab_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_02b_od4_0 :
    m9aab_02b_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_1 :
    m9aab_02b_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_2 :
    m9aab_02b_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_3 :
    m9aab_02b_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_4 :
    m9aab_02b_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_5 :
    m9aab_02b_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_6 :
    m9aab_02b_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_7 :
    m9aab_02b_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_8 :
    m9aab_02b_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_9 :
    m9aab_02b_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_10 :
    m9aab_02b_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_11 :
    m9aab_02b_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_12 :
    m9aab_02b_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_13 :
    m9aab_02b_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_14 :
    m9aab_02b_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_15 :
    m9aab_02b_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_16 :
    m9aab_02b_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_17 :
    m9aab_02b_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_18 :
    m9aab_02b_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_19 :
    m9aab_02b_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_20 :
    m9aab_02b_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_21 :
    m9aab_02b_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_22 :
    m9aab_02b_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_23 :
    m9aab_02b_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_24 :
    m9aab_02b_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_25 :
    m9aab_02b_odBoxOk 4
      ⟨389, 390, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_26 :
    m9aab_02b_odBoxOk 4
      ⟨390, 391, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_27 :
    m9aab_02b_odBoxOk 4
      ⟨391, 392, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_28 :
    m9aab_02b_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_29 :
    m9aab_02b_odBoxOk 4
      ⟨393, 394, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_30 :
    m9aab_02b_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_31 :
    m9aab_02b_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_32 :
    m9aab_02b_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_33 :
    m9aab_02b_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_34 :
    m9aab_02b_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_35 :
    m9aab_02b_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_36 :
    m9aab_02b_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_37 :
    m9aab_02b_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_38 :
    m9aab_02b_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_39 :
    m9aab_02b_odBoxOk 4
      ⟨204, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_40 :
    m9aab_02b_odBoxOk 4
      ⟨205, 206, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_41 :
    m9aab_02b_odBoxOk 4
      ⟨103, 104, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_42 :
    m9aab_02b_odBoxOk 4
      ⟨104, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_43 :
    m9aab_02b_odBoxOk 4
      ⟨105, 106, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_44 :
    m9aab_02b_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_45 :
    m9aab_02b_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_46 :
    m9aab_02b_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_47 :
    m9aab_02b_odBoxOk 4
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_48 :
    m9aab_02b_odBoxOk 4
      ⟨110, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_49 :
    m9aab_02b_odBoxOk 4
      ⟨111, 112, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_50 :
    m9aab_02b_odBoxOk 4
      ⟨112, 113, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_51 :
    m9aab_02b_odBoxOk 4
      ⟨113, 114, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_52 :
    m9aab_02b_odBoxOk 4
      ⟨114, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_53 :
    m9aab_02b_odBoxOk 4
      ⟨115, 116, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_54 :
    m9aab_02b_odBoxOk 4
      ⟨116, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_55 :
    m9aab_02b_odBoxOk 4
      ⟨117, 118, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_56 :
    m9aab_02b_odBoxOk 4
      ⟨118, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_57 :
    m9aab_02b_odBoxOk 4
      ⟨119, 120, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_58 :
    m9aab_02b_odBoxOk 4
      ⟨60, 61, 8, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_59 :
    m9aab_02b_odBoxOk 4
      ⟨61, 62, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_60 :
    m9aab_02b_odBoxOk 4
      ⟨62, 63, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_61 :
    m9aab_02b_odBoxOk 4
      ⟨63, 64, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_62 :
    m9aab_02b_odBoxOk 4
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_63 :
    m9aab_02b_odBoxOk 4
      ⟨65, 66, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_64 :
    m9aab_02b_odBoxOk 4
      ⟨66, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_65 :
    m9aab_02b_odBoxOk 4
      ⟨67, 68, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_66 :
    m9aab_02b_odBoxOk 4
      ⟨68, 69, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_67 :
    m9aab_02b_odBoxOk 4
      ⟨69, 70, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_68 :
    m9aab_02b_odBoxOk 4
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_69 :
    m9aab_02b_odBoxOk 4
      ⟨71, 72, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_70 :
    m9aab_02b_odBoxOk 4
      ⟨72, 73, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_71 :
    m9aab_02b_odBoxOk 4
      ⟨73, 74, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_72 :
    m9aab_02b_odBoxOk 4
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_73 :
    m9aab_02b_odBoxOk 4
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_74 :
    m9aab_02b_odBoxOk 4
      ⟨150, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_75 :
    m9aab_02b_odBoxOk 4
      ⟨151, 152, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_76 :
    m9aab_02b_odBoxOk 4
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_77 :
    m9aab_02b_odBoxOk 4
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_78 :
    m9aab_02b_odBoxOk 4
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_79 :
    m9aab_02b_odBoxOk 4
      ⟨155, 156, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_80 :
    m9aab_02b_odBoxOk 4
      ⟨156, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_81 :
    m9aab_02b_odBoxOk 4
      ⟨157, 158, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_82 :
    m9aab_02b_odBoxOk 4
      ⟨158, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_83 :
    m9aab_02b_odBoxOk 4
      ⟨159, 160, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_84 :
    m9aab_02b_odBoxOk 4
      ⟨160, 161, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_85 :
    m9aab_02b_odBoxOk 4
      ⟨161, 162, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_86 :
    m9aab_02b_odBoxOk 4
      ⟨162, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_87 :
    m9aab_02b_odBoxOk 4
      ⟨163, 164, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_88 :
    m9aab_02b_odBoxOk 4
      ⟨164, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_89 :
    m9aab_02b_odBoxOk 4
      ⟨165, 166, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_90 :
    m9aab_02b_odBoxOk 4
      ⟨166, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_91 :
    m9aab_02b_odBoxOk 4
      ⟨167, 168, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_92 :
    m9aab_02b_odBoxOk 4
      ⟨168, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_93 :
    m9aab_02b_odBoxOk 4
      ⟨169, 170, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_94 :
    m9aab_02b_odBoxOk 4
      ⟨170, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_95 :
    m9aab_02b_odBoxOk 4
      ⟨171, 173, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_96 :
    m9aab_02b_odBoxOk 4
      ⟨173, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_97 :
    m9aab_02b_odBoxOk 4
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_98 :
    m9aab_02b_odBoxOk 4
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_99 :
    m9aab_02b_odBoxOk 4
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_100 :
    m9aab_02b_odBoxOk 4
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_101 :
    m9aab_02b_odBoxOk 4
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_102 :
    m9aab_02b_odBoxOk 4
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_103 :
    m9aab_02b_odBoxOk 4
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_104 :
    m9aab_02b_odBoxOk 4
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_105 :
    m9aab_02b_odBoxOk 4
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_106 :
    m9aab_02b_odBoxOk 4
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_107 :
    m9aab_02b_odBoxOk 4
      ⟨195, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_108 :
    m9aab_02b_odBoxOk 4
      ⟨197, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_109 :
    m9aab_02b_odBoxOk 4
      ⟨199, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_110 :
    m9aab_02b_odBoxOk 4
      ⟨201, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_111 :
    m9aab_02b_odBoxOk 4
      ⟨203, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_112 :
    m9aab_02b_odBoxOk 4
      ⟨205, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_113 :
    m9aab_02b_odBoxOk 4
      ⟨207, 209, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_114 :
    m9aab_02b_odBoxOk 4
      ⟨209, 213, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_115 :
    m9aab_02b_odBoxOk 4
      ⟨213, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_116 :
    m9aab_02b_odBoxOk 4
      ⟨217, 221, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_117 :
    m9aab_02b_odBoxOk 4
      ⟨221, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_118 :
    m9aab_02b_odBoxOk 4
      ⟨225, 229, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_119 :
    m9aab_02b_odBoxOk 4
      ⟨229, 233, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_120 :
    m9aab_02b_odBoxOk 4
      ⟨233, 237, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_121 :
    m9aab_02b_odBoxOk 4
      ⟨237, 241, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_122 :
    m9aab_02b_odBoxOk 4
      ⟨241, 245, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_123 :
    m9aab_02b_odBoxOk 4
      ⟨245, 249, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_124 :
    m9aab_02b_odBoxOk 4
      ⟨249, 253, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_125 :
    m9aab_02b_odBoxOk 4
      ⟨253, 257, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_126 :
    m9aab_02b_odBoxOk 4
      ⟨257, 261, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_127 :
    m9aab_02b_odBoxOk 4
      ⟨261, 265, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_128 :
    m9aab_02b_odBoxOk 4
      ⟨265, 269, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_129 :
    m9aab_02b_odBoxOk 4
      ⟨269, 273, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_130 :
    m9aab_02b_odBoxOk 4
      ⟨273, 277, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_131 :
    m9aab_02b_odBoxOk 4
      ⟨277, 285, 16, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_132 :
    m9aab_02b_odBoxOk 4
      ⟨285, 293, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_133 :
    m9aab_02b_odBoxOk 4
      ⟨293, 301, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_134 :
    m9aab_02b_odBoxOk 4
      ⟨301, 309, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_135 :
    m9aab_02b_odBoxOk 4
      ⟨309, 317, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_136 :
    m9aab_02b_odBoxOk 4
      ⟨317, 325, 16, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_137 :
    m9aab_02b_odBoxOk 4
      ⟨325, 333, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_138 :
    m9aab_02b_odBoxOk 4
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_139 :
    m9aab_02b_odBoxOk 4
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_140 :
    m9aab_02b_odBoxOk 4
      ⟨349, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_141 :
    m9aab_02b_odBoxOk 4
      ⟨357, 365, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_142 :
    m9aab_02b_odBoxOk 4
      ⟨365, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_143 :
    m9aab_02b_odBoxOk 4
      ⟨373, 381, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_144 :
    m9aab_02b_odBoxOk 4
      ⟨381, 389, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_145 :
    m9aab_02b_odBoxOk 4
      ⟨389, 397, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_146 :
    m9aab_02b_odBoxOk 4
      ⟨397, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_147 :
    m9aab_02b_odBoxOk 4
      ⟨405, 413, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_148 :
    m9aab_02b_odBoxOk 4
      ⟨413, 421, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_149 :
    m9aab_02b_odBoxOk 4
      ⟨421, 437, 16, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_150 :
    m9aab_02b_odBoxOk 4
      ⟨437, 453, 16, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_151 :
    m9aab_02b_odBoxOk 4
      ⟨453, 469, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_152 :
    m9aab_02b_odBoxOk 4
      ⟨469, 485, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_153 :
    m9aab_02b_odBoxOk 4
      ⟨485, 501, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_154 :
    m9aab_02b_odBoxOk 4
      ⟨501, 517, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_155 :
    m9aab_02b_odBoxOk 4
      ⟨517, 533, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_156 :
    m9aab_02b_odBoxOk 4
      ⟨533, 549, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_157 :
    m9aab_02b_odBoxOk 4
      ⟨549, 565, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_158 :
    m9aab_02b_odBoxOk 4
      ⟨565, 581, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_159 :
    m9aab_02b_odBoxOk 4
      ⟨581, 597, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_160 :
    m9aab_02b_odBoxOk 4
      ⟨597, 613, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_161 :
    m9aab_02b_odBoxOk 4
      ⟨613, 629, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_162 :
    m9aab_02b_odBoxOk 4
      ⟨629, 645, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_163 :
    m9aab_02b_odBoxOk 4
      ⟨645, 661, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_164 :
    m9aab_02b_odBoxOk 4
      ⟨661, 677, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_165 :
    m9aab_02b_odBoxOk 4
      ⟨677, 693, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_166 :
    m9aab_02b_odBoxOk 4
      ⟨693, 709, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_167 :
    m9aab_02b_odBoxOk 4
      ⟨709, 741, 16, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_168 :
    m9aab_02b_odBoxOk 4
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_02b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02b_pPos m9aab_02b_pNeg m9aab_02b_pPosCol m9aab_02b_pNegCol
      8248 8256 21910 21935 16000 4
      48 1
      62 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02b_pPos m9aab_02b_pNeg m9aab_02b_pPosCol m9aab_02b_pNegCol
      8248 8256 21910 21935 16000 4
      48 1
      5 1 (m9aab_02b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_59 <|
  hr
private theorem m9aab_02b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02b_pPos m9aab_02b_pNeg m9aab_02b_pPosCol m9aab_02b_pNegCol
      8248 8256 21910 21935 16000 4
      48 1
      233 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02b_pPos m9aab_02b_pNeg m9aab_02b_pPosCol m9aab_02b_pNegCol
      8248 8256 21910 21935 16000 4
      48 1
      62 8 (m9aab_02b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_119 <|
  hr
private theorem m9aab_02b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02b_pPos m9aab_02b_pNeg m9aab_02b_pPosCol m9aab_02b_pNegCol
      8248 8256 21910 21935 16000 4
      48 1
      233 16 m9aab_02b_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_02b_od4_168 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_02b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_02b_pPos m9aab_02b_pNeg m9aab_02b_pPosCol m9aab_02b_pNegCol
      8248 8256 21910 21935 16000 4
      48 1
      5 1 m9aab_02b_od4_boxes = true :=
  m9aab_02b_od4_ok_s0 <|
  m9aab_02b_od4_ok_s1 <|
  m9aab_02b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
