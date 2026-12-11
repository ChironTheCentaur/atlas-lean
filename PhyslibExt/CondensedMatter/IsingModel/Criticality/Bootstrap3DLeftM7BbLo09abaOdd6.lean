/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo09abaCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.515]x[1.34625,1.347187]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bblo_09aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_09aba_od6_0 :
    m7bblo_09aba_odBoxOk 6
      ⟨56, 57, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_1 :
    m7bblo_09aba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_2 :
    m7bblo_09aba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_3 :
    m7bblo_09aba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_4 :
    m7bblo_09aba_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_5 :
    m7bblo_09aba_odBoxOk 6
      ⟨118, 119, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_6 :
    m7bblo_09aba_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_7 :
    m7bblo_09aba_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_8 :
    m7bblo_09aba_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_9 :
    m7bblo_09aba_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_10 :
    m7bblo_09aba_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_11 :
    m7bblo_09aba_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_12 :
    m7bblo_09aba_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_13 :
    m7bblo_09aba_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_14 :
    m7bblo_09aba_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_15 :
    m7bblo_09aba_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_16 :
    m7bblo_09aba_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_17 :
    m7bblo_09aba_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_18 :
    m7bblo_09aba_odBoxOk 6
      ⟨246, 247, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_19 :
    m7bblo_09aba_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_20 :
    m7bblo_09aba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_21 :
    m7bblo_09aba_odBoxOk 6
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_22 :
    m7bblo_09aba_odBoxOk 6
      ⟨250, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_23 :
    m7bblo_09aba_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_24 :
    m7bblo_09aba_odBoxOk 6
      ⟨126, 127, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_25 :
    m7bblo_09aba_odBoxOk 6
      ⟨127, 128, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_26 :
    m7bblo_09aba_odBoxOk 6
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_27 :
    m7bblo_09aba_odBoxOk 6
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_28 :
    m7bblo_09aba_odBoxOk 6
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_29 :
    m7bblo_09aba_odBoxOk 6
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_30 :
    m7bblo_09aba_odBoxOk 6
      ⟨132, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_31 :
    m7bblo_09aba_odBoxOk 6
      ⟨133, 134, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_32 :
    m7bblo_09aba_odBoxOk 6
      ⟨67, 68, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_33 :
    m7bblo_09aba_odBoxOk 6
      ⟨68, 69, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_34 :
    m7bblo_09aba_odBoxOk 6
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_35 :
    m7bblo_09aba_odBoxOk 6
      ⟨70, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_36 :
    m7bblo_09aba_odBoxOk 6
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_37 :
    m7bblo_09aba_odBoxOk 6
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_38 :
    m7bblo_09aba_odBoxOk 6
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_39 :
    m7bblo_09aba_odBoxOk 6
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_40 :
    m7bblo_09aba_odBoxOk 6
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_41 :
    m7bblo_09aba_odBoxOk 6
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_42 :
    m7bblo_09aba_odBoxOk 6
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_43 :
    m7bblo_09aba_odBoxOk 6
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_44 :
    m7bblo_09aba_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_45 :
    m7bblo_09aba_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_46 :
    m7bblo_09aba_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_47 :
    m7bblo_09aba_odBoxOk 6
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_48 :
    m7bblo_09aba_odBoxOk 6
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_49 :
    m7bblo_09aba_odBoxOk 6
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_50 :
    m7bblo_09aba_odBoxOk 6
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_51 :
    m7bblo_09aba_odBoxOk 6
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_52 :
    m7bblo_09aba_odBoxOk 6
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_53 :
    m7bblo_09aba_odBoxOk 6
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_54 :
    m7bblo_09aba_odBoxOk 6
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_55 :
    m7bblo_09aba_odBoxOk 6
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_56 :
    m7bblo_09aba_odBoxOk 6
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_57 :
    m7bblo_09aba_odBoxOk 6
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_58 :
    m7bblo_09aba_odBoxOk 6
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_59 :
    m7bblo_09aba_odBoxOk 6
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_60 :
    m7bblo_09aba_odBoxOk 6
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_61 :
    m7bblo_09aba_odBoxOk 6
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_62 :
    m7bblo_09aba_odBoxOk 6
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_63 :
    m7bblo_09aba_odBoxOk 6
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_64 :
    m7bblo_09aba_odBoxOk 6
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_65 :
    m7bblo_09aba_odBoxOk 6
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_66 :
    m7bblo_09aba_odBoxOk 6
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_67 :
    m7bblo_09aba_odBoxOk 6
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_68 :
    m7bblo_09aba_odBoxOk 6
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_69 :
    m7bblo_09aba_odBoxOk 6
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_70 :
    m7bblo_09aba_odBoxOk 6
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_71 :
    m7bblo_09aba_odBoxOk 6
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_72 :
    m7bblo_09aba_odBoxOk 6
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_73 :
    m7bblo_09aba_odBoxOk 6
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_74 :
    m7bblo_09aba_odBoxOk 6
      ⟨109, 110, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_75 :
    m7bblo_09aba_odBoxOk 6
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_76 :
    m7bblo_09aba_odBoxOk 6
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_77 :
    m7bblo_09aba_odBoxOk 6
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_78 :
    m7bblo_09aba_odBoxOk 6
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_79 :
    m7bblo_09aba_odBoxOk 6
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_80 :
    m7bblo_09aba_odBoxOk 6
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_81 :
    m7bblo_09aba_odBoxOk 6
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_82 :
    m7bblo_09aba_odBoxOk 6
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_83 :
    m7bblo_09aba_odBoxOk 6
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_84 :
    m7bblo_09aba_odBoxOk 6
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_85 :
    m7bblo_09aba_odBoxOk 6
      ⟨65, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_86 :
    m7bblo_09aba_odBoxOk 6
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_87 :
    m7bblo_09aba_odBoxOk 6
      ⟨69, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_88 :
    m7bblo_09aba_odBoxOk 6
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_89 :
    m7bblo_09aba_odBoxOk 6
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_90 :
    m7bblo_09aba_odBoxOk 6
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_91 :
    m7bblo_09aba_odBoxOk 6
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_92 :
    m7bblo_09aba_odBoxOk 6
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_93 :
    m7bblo_09aba_odBoxOk 6
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_94 :
    m7bblo_09aba_odBoxOk 6
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_95 :
    m7bblo_09aba_odBoxOk 6
      ⟨85, 87, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_96 :
    m7bblo_09aba_odBoxOk 6
      ⟨87, 91, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_97 :
    m7bblo_09aba_odBoxOk 6
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_98 :
    m7bblo_09aba_odBoxOk 6
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_99 :
    m7bblo_09aba_odBoxOk 6
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_100 :
    m7bblo_09aba_odBoxOk 6
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_101 :
    m7bblo_09aba_odBoxOk 6
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_102 :
    m7bblo_09aba_odBoxOk 6
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_103 :
    m7bblo_09aba_odBoxOk 6
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_104 :
    m7bblo_09aba_odBoxOk 6
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_105 :
    m7bblo_09aba_odBoxOk 6
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_106 :
    m7bblo_09aba_odBoxOk 6
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_107 :
    m7bblo_09aba_odBoxOk 6
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_108 :
    m7bblo_09aba_odBoxOk 6
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_109 :
    m7bblo_09aba_odBoxOk 6
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_110 :
    m7bblo_09aba_odBoxOk 6
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_111 :
    m7bblo_09aba_odBoxOk 6
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_112 :
    m7bblo_09aba_odBoxOk 6
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_113 :
    m7bblo_09aba_odBoxOk 6
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_114 :
    m7bblo_09aba_odBoxOk 6
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_09aba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09aba_pPos m7bblo_09aba_pNeg m7bblo_09aba_pPosCol m7bblo_09aba_pNegCol
      8228 8240 21540 21555 16000 6
      48 1
      95 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09aba_pPos m7bblo_09aba_pNeg m7bblo_09aba_pPosCol m7bblo_09aba_pNegCol
      8228 8240 21540 21555 16000 6
      48 1
      7 1 (m7bblo_09aba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_59 <|
  hr
private theorem m7bblo_09aba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09aba_pPos m7bblo_09aba_pNeg m7bblo_09aba_pPosCol m7bblo_09aba_pNegCol
      8228 8240 21540 21555 16000 6
      48 1
      95 8 m7bblo_09aba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_09aba_od6_114 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_09aba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_09aba_pPos m7bblo_09aba_pNeg m7bblo_09aba_pPosCol m7bblo_09aba_pNegCol
      8228 8240 21540 21555 16000 6
      48 1
      7 1 m7bblo_09aba_od6_boxes = true :=
  m7bblo_09aba_od6_ok_s0 <|
  m7bblo_09aba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
