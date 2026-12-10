/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA04baaCore

/-!
# Mixed Odd Chunk 8 for `[0.5165,0.51675]x[1.36,1.360781]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9aaa_04baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_04baa_od8_0 :
    m9aaa_04baa_odBoxOk 8
      ⟨72, 73, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_1 :
    m9aaa_04baa_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_2 :
    m9aaa_04baa_odBoxOk 8
      ⟨148, 149, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_3 :
    m9aaa_04baa_odBoxOk 8
      ⟨149, 150, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_4 :
    m9aaa_04baa_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_5 :
    m9aaa_04baa_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_6 :
    m9aaa_04baa_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_7 :
    m9aaa_04baa_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_8 :
    m9aaa_04baa_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_9 :
    m9aaa_04baa_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_10 :
    m9aaa_04baa_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_11 :
    m9aaa_04baa_odBoxOk 8
      ⟨314, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_12 :
    m9aaa_04baa_odBoxOk 8
      ⟨315, 316, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_13 :
    m9aaa_04baa_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_14 :
    m9aaa_04baa_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_15 :
    m9aaa_04baa_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_16 :
    m9aaa_04baa_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_17 :
    m9aaa_04baa_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_18 :
    m9aaa_04baa_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_19 :
    m9aaa_04baa_odBoxOk 8
      ⟨644, 645, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_20 :
    m9aaa_04baa_odBoxOk 8
      ⟨645, 646, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_21 :
    m9aaa_04baa_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_22 :
    m9aaa_04baa_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_23 :
    m9aaa_04baa_odBoxOk 8
      ⟨648, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_24 :
    m9aaa_04baa_odBoxOk 8
      ⟨649, 650, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_25 :
    m9aaa_04baa_odBoxOk 8
      ⟨1300, 1301, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_26 :
    m9aaa_04baa_odBoxOk 8
      ⟨1301, 1302, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_27 :
    m9aaa_04baa_odBoxOk 8
      ⟨1302, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_28 :
    m9aaa_04baa_odBoxOk 8
      ⟨1303, 1304, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_29 :
    m9aaa_04baa_odBoxOk 8
      ⟨1304, 1305, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_30 :
    m9aaa_04baa_odBoxOk 8
      ⟨1305, 1306, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_31 :
    m9aaa_04baa_odBoxOk 8
      ⟨1306, 1307, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_32 :
    m9aaa_04baa_odBoxOk 8
      ⟨1307, 1308, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_33 :
    m9aaa_04baa_odBoxOk 8
      ⟨654, 655, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_34 :
    m9aaa_04baa_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_35 :
    m9aaa_04baa_odBoxOk 8
      ⟨656, 657, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_36 :
    m9aaa_04baa_odBoxOk 8
      ⟨657, 658, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_37 :
    m9aaa_04baa_odBoxOk 8
      ⟨658, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_38 :
    m9aaa_04baa_odBoxOk 8
      ⟨659, 660, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_39 :
    m9aaa_04baa_odBoxOk 8
      ⟨330, 331, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_40 :
    m9aaa_04baa_odBoxOk 8
      ⟨331, 332, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_41 :
    m9aaa_04baa_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_42 :
    m9aaa_04baa_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_43 :
    m9aaa_04baa_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_44 :
    m9aaa_04baa_odBoxOk 8
      ⟨335, 336, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_45 :
    m9aaa_04baa_odBoxOk 8
      ⟨336, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_46 :
    m9aaa_04baa_odBoxOk 8
      ⟨337, 338, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_47 :
    m9aaa_04baa_odBoxOk 8
      ⟨169, 170, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_48 :
    m9aaa_04baa_odBoxOk 8
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_49 :
    m9aaa_04baa_odBoxOk 8
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_50 :
    m9aaa_04baa_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_51 :
    m9aaa_04baa_odBoxOk 8
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_52 :
    m9aaa_04baa_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_53 :
    m9aaa_04baa_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_54 :
    m9aaa_04baa_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_55 :
    m9aaa_04baa_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_56 :
    m9aaa_04baa_odBoxOk 8
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_57 :
    m9aaa_04baa_odBoxOk 8
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_58 :
    m9aaa_04baa_odBoxOk 8
      ⟨180, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_59 :
    m9aaa_04baa_odBoxOk 8
      ⟨181, 182, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_60 :
    m9aaa_04baa_odBoxOk 8
      ⟨91, 92, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_61 :
    m9aaa_04baa_odBoxOk 8
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_62 :
    m9aaa_04baa_odBoxOk 8
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_63 :
    m9aaa_04baa_odBoxOk 8
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_64 :
    m9aaa_04baa_odBoxOk 8
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_65 :
    m9aaa_04baa_odBoxOk 8
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_66 :
    m9aaa_04baa_odBoxOk 8
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_67 :
    m9aaa_04baa_odBoxOk 8
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_68 :
    m9aaa_04baa_odBoxOk 8
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_69 :
    m9aaa_04baa_odBoxOk 8
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_70 :
    m9aaa_04baa_odBoxOk 8
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_71 :
    m9aaa_04baa_odBoxOk 8
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_72 :
    m9aaa_04baa_odBoxOk 8
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_73 :
    m9aaa_04baa_odBoxOk 8
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_74 :
    m9aaa_04baa_odBoxOk 8
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_75 :
    m9aaa_04baa_odBoxOk 8
      ⟨106, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_76 :
    m9aaa_04baa_odBoxOk 8
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_77 :
    m9aaa_04baa_odBoxOk 8
      ⟨108, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_78 :
    m9aaa_04baa_odBoxOk 8
      ⟨109, 110, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_79 :
    m9aaa_04baa_odBoxOk 8
      ⟨110, 111, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_80 :
    m9aaa_04baa_odBoxOk 8
      ⟨111, 112, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_81 :
    m9aaa_04baa_odBoxOk 8
      ⟨112, 113, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_82 :
    m9aaa_04baa_odBoxOk 8
      ⟨113, 114, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_83 :
    m9aaa_04baa_odBoxOk 8
      ⟨114, 115, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_84 :
    m9aaa_04baa_odBoxOk 8
      ⟨115, 117, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_85 :
    m9aaa_04baa_odBoxOk 8
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_86 :
    m9aaa_04baa_odBoxOk 8
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_87 :
    m9aaa_04baa_odBoxOk 8
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_88 :
    m9aaa_04baa_odBoxOk 8
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_89 :
    m9aaa_04baa_odBoxOk 8
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_90 :
    m9aaa_04baa_odBoxOk 8
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_91 :
    m9aaa_04baa_odBoxOk 8
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_92 :
    m9aaa_04baa_odBoxOk 8
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_93 :
    m9aaa_04baa_odBoxOk 8
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_94 :
    m9aaa_04baa_odBoxOk 8
      ⟨135, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_95 :
    m9aaa_04baa_odBoxOk 8
      ⟨137, 139, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_96 :
    m9aaa_04baa_odBoxOk 8
      ⟨139, 141, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_97 :
    m9aaa_04baa_odBoxOk 8
      ⟨141, 143, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_98 :
    m9aaa_04baa_odBoxOk 8
      ⟨143, 145, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_99 :
    m9aaa_04baa_odBoxOk 8
      ⟨145, 147, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_100 :
    m9aaa_04baa_odBoxOk 8
      ⟨147, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_101 :
    m9aaa_04baa_odBoxOk 8
      ⟨149, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_102 :
    m9aaa_04baa_odBoxOk 8
      ⟨151, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_103 :
    m9aaa_04baa_odBoxOk 8
      ⟨153, 157, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_104 :
    m9aaa_04baa_odBoxOk 8
      ⟨157, 161, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_105 :
    m9aaa_04baa_odBoxOk 8
      ⟨161, 165, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_106 :
    m9aaa_04baa_odBoxOk 8
      ⟨165, 169, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_107 :
    m9aaa_04baa_odBoxOk 8
      ⟨169, 173, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_108 :
    m9aaa_04baa_odBoxOk 8
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_109 :
    m9aaa_04baa_odBoxOk 8
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_110 :
    m9aaa_04baa_odBoxOk 8
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_111 :
    m9aaa_04baa_odBoxOk 8
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_112 :
    m9aaa_04baa_odBoxOk 8
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_113 :
    m9aaa_04baa_odBoxOk 8
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_114 :
    m9aaa_04baa_odBoxOk 8
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_115 :
    m9aaa_04baa_odBoxOk 8
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_116 :
    m9aaa_04baa_odBoxOk 8
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_117 :
    m9aaa_04baa_odBoxOk 8
      ⟨209, 213, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_118 :
    m9aaa_04baa_odBoxOk 8
      ⟨213, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_119 :
    m9aaa_04baa_odBoxOk 8
      ⟨217, 225, 8, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_120 :
    m9aaa_04baa_odBoxOk 8
      ⟨225, 233, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_121 :
    m9aaa_04baa_odBoxOk 8
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_122 :
    m9aaa_04baa_odBoxOk 8
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_123 :
    m9aaa_04baa_odBoxOk 8
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_124 :
    m9aaa_04baa_odBoxOk 8
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_125 :
    m9aaa_04baa_odBoxOk 8
      ⟨265, 273, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_126 :
    m9aaa_04baa_odBoxOk 8
      ⟨273, 281, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_127 :
    m9aaa_04baa_odBoxOk 8
      ⟨281, 289, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_128 :
    m9aaa_04baa_odBoxOk 8
      ⟨289, 297, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_129 :
    m9aaa_04baa_odBoxOk 8
      ⟨297, 305, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_130 :
    m9aaa_04baa_odBoxOk 8
      ⟨305, 313, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_131 :
    m9aaa_04baa_odBoxOk 8
      ⟨313, 321, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_132 :
    m9aaa_04baa_odBoxOk 8
      ⟨321, 329, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_133 :
    m9aaa_04baa_odBoxOk 8
      ⟨329, 337, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_134 :
    m9aaa_04baa_odBoxOk 8
      ⟨337, 353, 8, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_135 :
    m9aaa_04baa_odBoxOk 8
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_136 :
    m9aaa_04baa_odBoxOk 8
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 8
      48 1
      182 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 8
      48 1
      9 1 (m9aaa_04baa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_59 <|
  hr
private theorem m9aaa_04baa_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 8
      48 1
      225 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 8
      48 1
      182 16 (m9aaa_04baa_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_119 <|
  hr
private theorem m9aaa_04baa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 8
      48 1
      225 8 m9aaa_04baa_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od8_136 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_04baa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 8
      48 1
      9 1 m9aaa_04baa_od8_boxes = true :=
  m9aaa_04baa_od8_ok_s0 <|
  m9aaa_04baa_od8_ok_s1 <|
  m9aaa_04baa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
