/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16abaCore

/-!
# Mixed Odd Chunk 5 for `[0.516,0.5165]x[1.28125,1.2825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m8b_16aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aba_od5_0 :
    m8b_16aba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_1 :
    m8b_16aba_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_2 :
    m8b_16aba_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_3 :
    m8b_16aba_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_4 :
    m8b_16aba_odBoxOk 5
      ⟨199, 200, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_5 :
    m8b_16aba_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_6 :
    m8b_16aba_odBoxOk 5
      ⟨201, 202, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_7 :
    m8b_16aba_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_8 :
    m8b_16aba_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_9 :
    m8b_16aba_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_10 :
    m8b_16aba_odBoxOk 5
      ⟨205, 206, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_11 :
    m8b_16aba_odBoxOk 5
      ⟨206, 207, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_12 :
    m8b_16aba_odBoxOk 5
      ⟨414, 415, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_13 :
    m8b_16aba_odBoxOk 5
      ⟨415, 416, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_14 :
    m8b_16aba_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_15 :
    m8b_16aba_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_16 :
    m8b_16aba_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_17 :
    m8b_16aba_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_18 :
    m8b_16aba_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_19 :
    m8b_16aba_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_20 :
    m8b_16aba_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_21 :
    m8b_16aba_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_22 :
    m8b_16aba_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_23 :
    m8b_16aba_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_24 :
    m8b_16aba_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_25 :
    m8b_16aba_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_26 :
    m8b_16aba_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_27 :
    m8b_16aba_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_28 :
    m8b_16aba_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_29 :
    m8b_16aba_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_30 :
    m8b_16aba_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_31 :
    m8b_16aba_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_32 :
    m8b_16aba_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_33 :
    m8b_16aba_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_34 :
    m8b_16aba_odBoxOk 5
      ⟨436, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_35 :
    m8b_16aba_odBoxOk 5
      ⟨437, 438, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_36 :
    m8b_16aba_odBoxOk 5
      ⟨219, 220, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_37 :
    m8b_16aba_odBoxOk 5
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_38 :
    m8b_16aba_odBoxOk 5
      ⟨221, 222, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_39 :
    m8b_16aba_odBoxOk 5
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_40 :
    m8b_16aba_odBoxOk 5
      ⟨223, 224, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_41 :
    m8b_16aba_odBoxOk 5
      ⟨224, 225, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_42 :
    m8b_16aba_odBoxOk 5
      ⟨225, 226, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_43 :
    m8b_16aba_odBoxOk 5
      ⟨226, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_44 :
    m8b_16aba_odBoxOk 5
      ⟨227, 228, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_45 :
    m8b_16aba_odBoxOk 5
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_46 :
    m8b_16aba_odBoxOk 5
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_47 :
    m8b_16aba_odBoxOk 5
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_48 :
    m8b_16aba_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_49 :
    m8b_16aba_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_50 :
    m8b_16aba_odBoxOk 5
      ⟨233, 234, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_51 :
    m8b_16aba_odBoxOk 5
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_52 :
    m8b_16aba_odBoxOk 5
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_53 :
    m8b_16aba_odBoxOk 5
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_54 :
    m8b_16aba_odBoxOk 5
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_55 :
    m8b_16aba_odBoxOk 5
      ⟨119, 120, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_56 :
    m8b_16aba_odBoxOk 5
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_57 :
    m8b_16aba_odBoxOk 5
      ⟨121, 122, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_58 :
    m8b_16aba_odBoxOk 5
      ⟨122, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_59 :
    m8b_16aba_odBoxOk 5
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_60 :
    m8b_16aba_odBoxOk 5
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_61 :
    m8b_16aba_odBoxOk 5
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_62 :
    m8b_16aba_odBoxOk 5
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_63 :
    m8b_16aba_odBoxOk 5
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_64 :
    m8b_16aba_odBoxOk 5
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_65 :
    m8b_16aba_odBoxOk 5
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_66 :
    m8b_16aba_odBoxOk 5
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_67 :
    m8b_16aba_odBoxOk 5
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_68 :
    m8b_16aba_odBoxOk 5
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_69 :
    m8b_16aba_odBoxOk 5
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_70 :
    m8b_16aba_odBoxOk 5
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_71 :
    m8b_16aba_odBoxOk 5
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_72 :
    m8b_16aba_odBoxOk 5
      ⟨136, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_73 :
    m8b_16aba_odBoxOk 5
      ⟨137, 139, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_74 :
    m8b_16aba_odBoxOk 5
      ⟨139, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_75 :
    m8b_16aba_odBoxOk 5
      ⟨141, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_76 :
    m8b_16aba_odBoxOk 5
      ⟨143, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_77 :
    m8b_16aba_odBoxOk 5
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_78 :
    m8b_16aba_odBoxOk 5
      ⟨147, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_79 :
    m8b_16aba_odBoxOk 5
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_80 :
    m8b_16aba_odBoxOk 5
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_81 :
    m8b_16aba_odBoxOk 5
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_82 :
    m8b_16aba_odBoxOk 5
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_83 :
    m8b_16aba_odBoxOk 5
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_84 :
    m8b_16aba_odBoxOk 5
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_85 :
    m8b_16aba_odBoxOk 5
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_86 :
    m8b_16aba_odBoxOk 5
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_87 :
    m8b_16aba_odBoxOk 5
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_88 :
    m8b_16aba_odBoxOk 5
      ⟨167, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_89 :
    m8b_16aba_odBoxOk 5
      ⟨169, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_90 :
    m8b_16aba_odBoxOk 5
      ⟨173, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_91 :
    m8b_16aba_odBoxOk 5
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_92 :
    m8b_16aba_odBoxOk 5
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_93 :
    m8b_16aba_odBoxOk 5
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_94 :
    m8b_16aba_odBoxOk 5
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_95 :
    m8b_16aba_odBoxOk 5
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_96 :
    m8b_16aba_odBoxOk 5
      ⟨197, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_97 :
    m8b_16aba_odBoxOk 5
      ⟨201, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_98 :
    m8b_16aba_odBoxOk 5
      ⟨205, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_99 :
    m8b_16aba_odBoxOk 5
      ⟨209, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_100 :
    m8b_16aba_odBoxOk 5
      ⟨213, 217, 16, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_101 :
    m8b_16aba_odBoxOk 5
      ⟨217, 221, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_102 :
    m8b_16aba_odBoxOk 5
      ⟨221, 229, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_103 :
    m8b_16aba_odBoxOk 5
      ⟨229, 237, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_104 :
    m8b_16aba_odBoxOk 5
      ⟨237, 245, 16, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_105 :
    m8b_16aba_odBoxOk 5
      ⟨245, 253, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_106 :
    m8b_16aba_odBoxOk 5
      ⟨253, 261, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_107 :
    m8b_16aba_odBoxOk 5
      ⟨261, 269, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_108 :
    m8b_16aba_odBoxOk 5
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_109 :
    m8b_16aba_odBoxOk 5
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_110 :
    m8b_16aba_odBoxOk 5
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_111 :
    m8b_16aba_odBoxOk 5
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_112 :
    m8b_16aba_odBoxOk 5
      ⟨301, 317, 16, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_113 :
    m8b_16aba_odBoxOk 5
      ⟨317, 333, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_114 :
    m8b_16aba_odBoxOk 5
      ⟨333, 349, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_115 :
    m8b_16aba_odBoxOk 5
      ⟨349, 365, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_116 :
    m8b_16aba_odBoxOk 5
      ⟨365, 381, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_117 :
    m8b_16aba_odBoxOk 5
      ⟨381, 397, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_118 :
    m8b_16aba_odBoxOk 5
      ⟨397, 413, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_119 :
    m8b_16aba_odBoxOk 5
      ⟨413, 429, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_120 :
    m8b_16aba_odBoxOk 5
      ⟨429, 445, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_121 :
    m8b_16aba_odBoxOk 5
      ⟨445, 461, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_122 :
    m8b_16aba_odBoxOk 5
      ⟨461, 493, 16, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_123 :
    m8b_16aba_odBoxOk 5
      ⟨493, 525, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_124 :
    m8b_16aba_odBoxOk 5
      ⟨525, 557, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_125 :
    m8b_16aba_odBoxOk 5
      ⟨557, 589, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_126 :
    m8b_16aba_odBoxOk 5
      ⟨589, 621, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_127 :
    m8b_16aba_odBoxOk 5
      ⟨621, 653, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_128 :
    m8b_16aba_odBoxOk 5
      ⟨653, 685, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_129 :
    m8b_16aba_odBoxOk 5
      ⟨685, 717, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_130 :
    m8b_16aba_odBoxOk 5
      ⟨717, 768, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aba_pPos m8b_16aba_pNeg m8b_16aba_pPosCol m8b_16aba_pNegCol
      2064 2066 5125 5130 4000 5
      48 1
      124 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aba_pPos m8b_16aba_pNeg m8b_16aba_pPosCol m8b_16aba_pNegCol
      2064 2066 5125 5130 4000 5
      48 1
      6 1 (m8b_16aba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_59 <|
  hr
private theorem m8b_16aba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aba_pPos m8b_16aba_pNeg m8b_16aba_pPosCol m8b_16aba_pNegCol
      2064 2066 5125 5130 4000 5
      48 1
      429 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aba_pPos m8b_16aba_pNeg m8b_16aba_pPosCol m8b_16aba_pNegCol
      2064 2066 5125 5130 4000 5
      48 1
      124 16 (m8b_16aba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_119 <|
  hr
private theorem m8b_16aba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aba_pPos m8b_16aba_pNeg m8b_16aba_pPosCol m8b_16aba_pNegCol
      2064 2066 5125 5130 4000 5
      48 1
      429 16 m8b_16aba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aba_od5_130 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16aba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aba_pPos m8b_16aba_pNeg m8b_16aba_pPosCol m8b_16aba_pNegCol
      2064 2066 5125 5130 4000 5
      48 1
      6 1 m8b_16aba_od5_boxes = true :=
  m8b_16aba_od5_ok_s0 <|
  m8b_16aba_od5_ok_s1 <|
  m8b_16aba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
