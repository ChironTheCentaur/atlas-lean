/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404baCore

/-!
# Mixed Odd Chunk 8 for `[0.5165,0.51675]x[1.39,1.3905]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t04_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04ba_od8_0 :
    m9t04_04ba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_1 :
    m9t04_04ba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_2 :
    m9t04_04ba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_3 :
    m9t04_04ba_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_4 :
    m9t04_04ba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_5 :
    m9t04_04ba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_6 :
    m9t04_04ba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_7 :
    m9t04_04ba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_8 :
    m9t04_04ba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_9 :
    m9t04_04ba_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_10 :
    m9t04_04ba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_11 :
    m9t04_04ba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_12 :
    m9t04_04ba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_13 :
    m9t04_04ba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_14 :
    m9t04_04ba_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_15 :
    m9t04_04ba_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_16 :
    m9t04_04ba_odBoxOk 8
      ⟨322, 323, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_17 :
    m9t04_04ba_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_18 :
    m9t04_04ba_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_19 :
    m9t04_04ba_odBoxOk 8
      ⟨648, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_20 :
    m9t04_04ba_odBoxOk 8
      ⟨649, 650, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_21 :
    m9t04_04ba_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_22 :
    m9t04_04ba_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_23 :
    m9t04_04ba_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_24 :
    m9t04_04ba_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_25 :
    m9t04_04ba_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_26 :
    m9t04_04ba_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_27 :
    m9t04_04ba_odBoxOk 8
      ⟨328, 329, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_28 :
    m9t04_04ba_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_29 :
    m9t04_04ba_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_30 :
    m9t04_04ba_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_31 :
    m9t04_04ba_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_32 :
    m9t04_04ba_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_33 :
    m9t04_04ba_odBoxOk 8
      ⟨167, 168, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_34 :
    m9t04_04ba_odBoxOk 8
      ⟨168, 169, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_35 :
    m9t04_04ba_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_36 :
    m9t04_04ba_odBoxOk 8
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_37 :
    m9t04_04ba_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_38 :
    m9t04_04ba_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_39 :
    m9t04_04ba_odBoxOk 8
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_40 :
    m9t04_04ba_odBoxOk 8
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_41 :
    m9t04_04ba_odBoxOk 8
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_42 :
    m9t04_04ba_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_43 :
    m9t04_04ba_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_44 :
    m9t04_04ba_odBoxOk 8
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_45 :
    m9t04_04ba_odBoxOk 8
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_46 :
    m9t04_04ba_odBoxOk 8
      ⟨90, 91, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_47 :
    m9t04_04ba_odBoxOk 8
      ⟨91, 92, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_48 :
    m9t04_04ba_odBoxOk 8
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_49 :
    m9t04_04ba_odBoxOk 8
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_50 :
    m9t04_04ba_odBoxOk 8
      ⟨94, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_51 :
    m9t04_04ba_odBoxOk 8
      ⟨95, 96, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_52 :
    m9t04_04ba_odBoxOk 8
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_53 :
    m9t04_04ba_odBoxOk 8
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_54 :
    m9t04_04ba_odBoxOk 8
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_55 :
    m9t04_04ba_odBoxOk 8
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_56 :
    m9t04_04ba_odBoxOk 8
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_57 :
    m9t04_04ba_odBoxOk 8
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_58 :
    m9t04_04ba_odBoxOk 8
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_59 :
    m9t04_04ba_odBoxOk 8
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_60 :
    m9t04_04ba_odBoxOk 8
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_61 :
    m9t04_04ba_odBoxOk 8
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_62 :
    m9t04_04ba_odBoxOk 8
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_63 :
    m9t04_04ba_odBoxOk 8
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_64 :
    m9t04_04ba_odBoxOk 8
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_65 :
    m9t04_04ba_odBoxOk 8
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_66 :
    m9t04_04ba_odBoxOk 8
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_67 :
    m9t04_04ba_odBoxOk 8
      ⟨111, 113, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_68 :
    m9t04_04ba_odBoxOk 8
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_69 :
    m9t04_04ba_odBoxOk 8
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_70 :
    m9t04_04ba_odBoxOk 8
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_71 :
    m9t04_04ba_odBoxOk 8
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_72 :
    m9t04_04ba_odBoxOk 8
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_73 :
    m9t04_04ba_odBoxOk 8
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_74 :
    m9t04_04ba_odBoxOk 8
      ⟨125, 127, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_75 :
    m9t04_04ba_odBoxOk 8
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_76 :
    m9t04_04ba_odBoxOk 8
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_77 :
    m9t04_04ba_odBoxOk 8
      ⟨131, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_78 :
    m9t04_04ba_odBoxOk 8
      ⟨133, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_79 :
    m9t04_04ba_odBoxOk 8
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_80 :
    m9t04_04ba_odBoxOk 8
      ⟨137, 141, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_81 :
    m9t04_04ba_odBoxOk 8
      ⟨141, 145, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_82 :
    m9t04_04ba_odBoxOk 8
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_83 :
    m9t04_04ba_odBoxOk 8
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_84 :
    m9t04_04ba_odBoxOk 8
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_85 :
    m9t04_04ba_odBoxOk 8
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_86 :
    m9t04_04ba_odBoxOk 8
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_87 :
    m9t04_04ba_odBoxOk 8
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_88 :
    m9t04_04ba_odBoxOk 8
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_89 :
    m9t04_04ba_odBoxOk 8
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_90 :
    m9t04_04ba_odBoxOk 8
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_91 :
    m9t04_04ba_odBoxOk 8
      ⟨181, 185, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_92 :
    m9t04_04ba_odBoxOk 8
      ⟨185, 189, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_93 :
    m9t04_04ba_odBoxOk 8
      ⟨189, 197, 8, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_94 :
    m9t04_04ba_odBoxOk 8
      ⟨197, 205, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_95 :
    m9t04_04ba_odBoxOk 8
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_96 :
    m9t04_04ba_odBoxOk 8
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_97 :
    m9t04_04ba_odBoxOk 8
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_98 :
    m9t04_04ba_odBoxOk 8
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_99 :
    m9t04_04ba_odBoxOk 8
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_100 :
    m9t04_04ba_odBoxOk 8
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_101 :
    m9t04_04ba_odBoxOk 8
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_102 :
    m9t04_04ba_odBoxOk 8
      ⟨261, 269, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_103 :
    m9t04_04ba_odBoxOk 8
      ⟨269, 277, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_104 :
    m9t04_04ba_odBoxOk 8
      ⟨277, 285, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_105 :
    m9t04_04ba_odBoxOk 8
      ⟨285, 293, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_106 :
    m9t04_04ba_odBoxOk 8
      ⟨293, 301, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_107 :
    m9t04_04ba_odBoxOk 8
      ⟨301, 309, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_108 :
    m9t04_04ba_odBoxOk 8
      ⟨309, 325, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_109 :
    m9t04_04ba_odBoxOk 8
      ⟨325, 341, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_110 :
    m9t04_04ba_odBoxOk 8
      ⟨341, 357, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_111 :
    m9t04_04ba_odBoxOk 8
      ⟨714, 741, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_112 :
    m9t04_04ba_odBoxOk 8
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04ba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04ba_pPos m9t04_04ba_pNeg m9t04_04ba_pPosCol m9t04_04ba_pNegCol
      2066 2067 5560 5562 4000 8
      48 1
      104 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04ba_pPos m9t04_04ba_pNeg m9t04_04ba_pPosCol m9t04_04ba_pNegCol
      2066 2067 5560 5562 4000 8
      48 1
      9 1 (m9t04_04ba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_59 <|
  hr
private theorem m9t04_04ba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04ba_pPos m9t04_04ba_pNeg m9t04_04ba_pPosCol m9t04_04ba_pNegCol
      2066 2067 5560 5562 4000 8
      48 1
      104 8 m9t04_04ba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04ba_od8_112 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04_04ba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04ba_pPos m9t04_04ba_pNeg m9t04_04ba_pPosCol m9t04_04ba_pNegCol
      2066 2067 5560 5562 4000 8
      48 1
      9 1 m9t04_04ba_od8_boxes = true :=
  m9t04_04ba_od8_ok_s0 <|
  m9t04_04ba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
