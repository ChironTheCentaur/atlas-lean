/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09abaCore

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.515]x[1.29,1.29125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7ba_09aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_09aba_od5_0 :
    m7ba_09aba_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_1 :
    m7ba_09aba_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_2 :
    m7ba_09aba_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_3 :
    m7ba_09aba_odBoxOk 5
      ⟨99, 100, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_4 :
    m7ba_09aba_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_5 :
    m7ba_09aba_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_6 :
    m7ba_09aba_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_7 :
    m7ba_09aba_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_8 :
    m7ba_09aba_odBoxOk 5
      ⟨408, 409, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_9 :
    m7ba_09aba_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_10 :
    m7ba_09aba_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_11 :
    m7ba_09aba_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_12 :
    m7ba_09aba_odBoxOk 5
      ⟨412, 413, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_13 :
    m7ba_09aba_odBoxOk 5
      ⟨413, 414, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_14 :
    m7ba_09aba_odBoxOk 5
      ⟨414, 415, 64, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_15 :
    m7ba_09aba_odBoxOk 5
      ⟨415, 416, 64, 42, 17, 5, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_16 :
    m7ba_09aba_odBoxOk 5
      ⟨832, 833, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_17 :
    m7ba_09aba_odBoxOk 5
      ⟨833, 834, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_18 :
    m7ba_09aba_odBoxOk 5
      ⟨834, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_19 :
    m7ba_09aba_odBoxOk 5
      ⟨835, 836, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_20 :
    m7ba_09aba_odBoxOk 5
      ⟨418, 419, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_21 :
    m7ba_09aba_odBoxOk 5
      ⟨419, 420, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_22 :
    m7ba_09aba_odBoxOk 5
      ⟨420, 421, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_23 :
    m7ba_09aba_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_24 :
    m7ba_09aba_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_25 :
    m7ba_09aba_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_26 :
    m7ba_09aba_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_27 :
    m7ba_09aba_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_28 :
    m7ba_09aba_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_29 :
    m7ba_09aba_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_30 :
    m7ba_09aba_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_31 :
    m7ba_09aba_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_32 :
    m7ba_09aba_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_33 :
    m7ba_09aba_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_34 :
    m7ba_09aba_odBoxOk 5
      ⟨216, 217, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_35 :
    m7ba_09aba_odBoxOk 5
      ⟨217, 218, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_36 :
    m7ba_09aba_odBoxOk 5
      ⟨218, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_37 :
    m7ba_09aba_odBoxOk 5
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_38 :
    m7ba_09aba_odBoxOk 5
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_39 :
    m7ba_09aba_odBoxOk 5
      ⟨221, 222, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_40 :
    m7ba_09aba_odBoxOk 5
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_41 :
    m7ba_09aba_odBoxOk 5
      ⟨223, 224, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_42 :
    m7ba_09aba_odBoxOk 5
      ⟨224, 225, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_43 :
    m7ba_09aba_odBoxOk 5
      ⟨225, 226, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_44 :
    m7ba_09aba_odBoxOk 5
      ⟨226, 227, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_45 :
    m7ba_09aba_odBoxOk 5
      ⟨227, 228, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_46 :
    m7ba_09aba_odBoxOk 5
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_47 :
    m7ba_09aba_odBoxOk 5
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_48 :
    m7ba_09aba_odBoxOk 5
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_49 :
    m7ba_09aba_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_50 :
    m7ba_09aba_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_51 :
    m7ba_09aba_odBoxOk 5
      ⟨233, 234, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_52 :
    m7ba_09aba_odBoxOk 5
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_53 :
    m7ba_09aba_odBoxOk 5
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_54 :
    m7ba_09aba_odBoxOk 5
      ⟨118, 119, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_55 :
    m7ba_09aba_odBoxOk 5
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_56 :
    m7ba_09aba_odBoxOk 5
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_57 :
    m7ba_09aba_odBoxOk 5
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_58 :
    m7ba_09aba_odBoxOk 5
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_59 :
    m7ba_09aba_odBoxOk 5
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_60 :
    m7ba_09aba_odBoxOk 5
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_61 :
    m7ba_09aba_odBoxOk 5
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_62 :
    m7ba_09aba_odBoxOk 5
      ⟨126, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_63 :
    m7ba_09aba_odBoxOk 5
      ⟨127, 128, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_64 :
    m7ba_09aba_odBoxOk 5
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_65 :
    m7ba_09aba_odBoxOk 5
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_66 :
    m7ba_09aba_odBoxOk 5
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_67 :
    m7ba_09aba_odBoxOk 5
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_68 :
    m7ba_09aba_odBoxOk 5
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_69 :
    m7ba_09aba_odBoxOk 5
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_70 :
    m7ba_09aba_odBoxOk 5
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_71 :
    m7ba_09aba_odBoxOk 5
      ⟨71, 72, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_72 :
    m7ba_09aba_odBoxOk 5
      ⟨72, 73, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_73 :
    m7ba_09aba_odBoxOk 5
      ⟨73, 74, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_74 :
    m7ba_09aba_odBoxOk 5
      ⟨74, 75, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_75 :
    m7ba_09aba_odBoxOk 5
      ⟨75, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_76 :
    m7ba_09aba_odBoxOk 5
      ⟨77, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_77 :
    m7ba_09aba_odBoxOk 5
      ⟨79, 81, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_78 :
    m7ba_09aba_odBoxOk 5
      ⟨81, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_79 :
    m7ba_09aba_odBoxOk 5
      ⟨83, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_80 :
    m7ba_09aba_odBoxOk 5
      ⟨85, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_81 :
    m7ba_09aba_odBoxOk 5
      ⟨87, 89, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_82 :
    m7ba_09aba_odBoxOk 5
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_83 :
    m7ba_09aba_odBoxOk 5
      ⟨91, 93, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_84 :
    m7ba_09aba_odBoxOk 5
      ⟨93, 95, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_85 :
    m7ba_09aba_odBoxOk 5
      ⟨95, 97, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_86 :
    m7ba_09aba_odBoxOk 5
      ⟨97, 99, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_87 :
    m7ba_09aba_odBoxOk 5
      ⟨99, 101, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_88 :
    m7ba_09aba_odBoxOk 5
      ⟨101, 103, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_89 :
    m7ba_09aba_odBoxOk 5
      ⟨103, 107, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_90 :
    m7ba_09aba_odBoxOk 5
      ⟨107, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_91 :
    m7ba_09aba_odBoxOk 5
      ⟨111, 115, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_92 :
    m7ba_09aba_odBoxOk 5
      ⟨115, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_93 :
    m7ba_09aba_odBoxOk 5
      ⟨119, 123, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_94 :
    m7ba_09aba_odBoxOk 5
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_95 :
    m7ba_09aba_odBoxOk 5
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_96 :
    m7ba_09aba_odBoxOk 5
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_97 :
    m7ba_09aba_odBoxOk 5
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_98 :
    m7ba_09aba_odBoxOk 5
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_99 :
    m7ba_09aba_odBoxOk 5
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_100 :
    m7ba_09aba_odBoxOk 5
      ⟨147, 151, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_101 :
    m7ba_09aba_odBoxOk 5
      ⟨151, 155, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_102 :
    m7ba_09aba_odBoxOk 5
      ⟨155, 163, 8, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_103 :
    m7ba_09aba_odBoxOk 5
      ⟨163, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_104 :
    m7ba_09aba_odBoxOk 5
      ⟨171, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_105 :
    m7ba_09aba_odBoxOk 5
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_106 :
    m7ba_09aba_odBoxOk 5
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_107 :
    m7ba_09aba_odBoxOk 5
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_108 :
    m7ba_09aba_odBoxOk 5
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_109 :
    m7ba_09aba_odBoxOk 5
      ⟨211, 219, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_110 :
    m7ba_09aba_odBoxOk 5
      ⟨219, 227, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_111 :
    m7ba_09aba_odBoxOk 5
      ⟨227, 235, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_112 :
    m7ba_09aba_odBoxOk 5
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_113 :
    m7ba_09aba_odBoxOk 5
      ⟨243, 251, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_114 :
    m7ba_09aba_odBoxOk 5
      ⟨251, 259, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_115 :
    m7ba_09aba_odBoxOk 5
      ⟨259, 275, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_116 :
    m7ba_09aba_odBoxOk 5
      ⟨275, 291, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_117 :
    m7ba_09aba_odBoxOk 5
      ⟨291, 307, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_118 :
    m7ba_09aba_odBoxOk 5
      ⟨307, 323, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_119 :
    m7ba_09aba_odBoxOk 5
      ⟨323, 339, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_120 :
    m7ba_09aba_odBoxOk 5
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_121 :
    m7ba_09aba_odBoxOk 5
      ⟨710, 739, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_122 :
    m7ba_09aba_odBoxOk 5
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 5
      48 1
      124 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 5
      48 1
      6 1 (m7ba_09aba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_59 <|
  hr
private theorem m7ba_09aba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 5
      48 1
      339 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 5
      48 1
      124 16 (m7ba_09aba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_119 <|
  hr
private theorem m7ba_09aba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 5
      48 1
      339 8 m7ba_09aba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od5_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_09aba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 5
      48 1
      6 1 m7ba_09aba_od5_boxes = true :=
  m7ba_09aba_od5_ok_s0 <|
  m7ba_09aba_od5_ok_s1 <|
  m7ba_09aba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
