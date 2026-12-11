/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00baCore

/-!
# Mixed Odd Chunk 1 for `[0.5165,0.517]x[1.3725,1.373]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9sbb_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00ba_od1_0 :
    m9sbb_00ba_odBoxOk 1
      ⟨16, 17, 8, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_1 :
    m9sbb_00ba_odBoxOk 1
      ⟨17, 18, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_2 :
    m9sbb_00ba_odBoxOk 1
      ⟨18, 19, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_3 :
    m9sbb_00ba_odBoxOk 1
      ⟨19, 20, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_4 :
    m9sbb_00ba_odBoxOk 1
      ⟨40, 41, 16, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_5 :
    m9sbb_00ba_odBoxOk 1
      ⟨41, 43, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_6 :
    m9sbb_00ba_odBoxOk 1
      ⟨43, 45, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_7 :
    m9sbb_00ba_odBoxOk 1
      ⟨45, 47, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_8 :
    m9sbb_00ba_odBoxOk 1
      ⟨47, 49, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_9 :
    m9sbb_00ba_odBoxOk 1
      ⟨49, 51, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_10 :
    m9sbb_00ba_odBoxOk 1
      ⟨51, 53, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_11 :
    m9sbb_00ba_odBoxOk 1
      ⟨53, 55, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_12 :
    m9sbb_00ba_odBoxOk 1
      ⟨55, 57, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_13 :
    m9sbb_00ba_odBoxOk 1
      ⟨57, 59, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_14 :
    m9sbb_00ba_odBoxOk 1
      ⟨59, 61, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_15 :
    m9sbb_00ba_odBoxOk 1
      ⟨61, 63, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_16 :
    m9sbb_00ba_odBoxOk 1
      ⟨63, 65, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_17 :
    m9sbb_00ba_odBoxOk 1
      ⟨65, 67, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_18 :
    m9sbb_00ba_odBoxOk 1
      ⟨67, 69, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_19 :
    m9sbb_00ba_odBoxOk 1
      ⟨69, 71, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_20 :
    m9sbb_00ba_odBoxOk 1
      ⟨71, 73, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_21 :
    m9sbb_00ba_odBoxOk 1
      ⟨73, 75, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_22 :
    m9sbb_00ba_odBoxOk 1
      ⟨75, 77, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_23 :
    m9sbb_00ba_odBoxOk 1
      ⟨77, 79, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_24 :
    m9sbb_00ba_odBoxOk 1
      ⟨79, 81, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_25 :
    m9sbb_00ba_odBoxOk 1
      ⟨81, 83, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_26 :
    m9sbb_00ba_odBoxOk 1
      ⟨83, 85, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_27 :
    m9sbb_00ba_odBoxOk 1
      ⟨85, 87, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_28 :
    m9sbb_00ba_odBoxOk 1
      ⟨87, 89, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_29 :
    m9sbb_00ba_odBoxOk 1
      ⟨89, 91, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_30 :
    m9sbb_00ba_odBoxOk 1
      ⟨91, 93, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_31 :
    m9sbb_00ba_odBoxOk 1
      ⟨93, 95, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_32 :
    m9sbb_00ba_odBoxOk 1
      ⟨95, 97, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_33 :
    m9sbb_00ba_odBoxOk 1
      ⟨97, 99, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_34 :
    m9sbb_00ba_odBoxOk 1
      ⟨99, 101, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_35 :
    m9sbb_00ba_odBoxOk 1
      ⟨101, 103, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_36 :
    m9sbb_00ba_odBoxOk 1
      ⟨103, 105, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_37 :
    m9sbb_00ba_odBoxOk 1
      ⟨105, 107, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_38 :
    m9sbb_00ba_odBoxOk 1
      ⟨107, 109, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_39 :
    m9sbb_00ba_odBoxOk 1
      ⟨109, 111, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_40 :
    m9sbb_00ba_odBoxOk 1
      ⟨111, 115, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_41 :
    m9sbb_00ba_odBoxOk 1
      ⟨115, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_42 :
    m9sbb_00ba_odBoxOk 1
      ⟨119, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_43 :
    m9sbb_00ba_odBoxOk 1
      ⟨123, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_44 :
    m9sbb_00ba_odBoxOk 1
      ⟨127, 131, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_45 :
    m9sbb_00ba_odBoxOk 1
      ⟨131, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_46 :
    m9sbb_00ba_odBoxOk 1
      ⟨135, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_47 :
    m9sbb_00ba_odBoxOk 1
      ⟨139, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_48 :
    m9sbb_00ba_odBoxOk 1
      ⟨143, 147, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_49 :
    m9sbb_00ba_odBoxOk 1
      ⟨147, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_50 :
    m9sbb_00ba_odBoxOk 1
      ⟨151, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_51 :
    m9sbb_00ba_odBoxOk 1
      ⟨155, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_52 :
    m9sbb_00ba_odBoxOk 1
      ⟨159, 163, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_53 :
    m9sbb_00ba_odBoxOk 1
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_54 :
    m9sbb_00ba_odBoxOk 1
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_55 :
    m9sbb_00ba_odBoxOk 1
      ⟨167, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_56 :
    m9sbb_00ba_odBoxOk 1
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_57 :
    m9sbb_00ba_odBoxOk 1
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_58 :
    m9sbb_00ba_odBoxOk 1
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_59 :
    m9sbb_00ba_odBoxOk 1
      ⟨175, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_60 :
    m9sbb_00ba_odBoxOk 1
      ⟨177, 179, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_61 :
    m9sbb_00ba_odBoxOk 1
      ⟨179, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_62 :
    m9sbb_00ba_odBoxOk 1
      ⟨181, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_63 :
    m9sbb_00ba_odBoxOk 1
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_64 :
    m9sbb_00ba_odBoxOk 1
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_65 :
    m9sbb_00ba_odBoxOk 1
      ⟨187, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_66 :
    m9sbb_00ba_odBoxOk 1
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_67 :
    m9sbb_00ba_odBoxOk 1
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_68 :
    m9sbb_00ba_odBoxOk 1
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_69 :
    m9sbb_00ba_odBoxOk 1
      ⟨195, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_70 :
    m9sbb_00ba_odBoxOk 1
      ⟨197, 201, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_71 :
    m9sbb_00ba_odBoxOk 1
      ⟨201, 205, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_72 :
    m9sbb_00ba_odBoxOk 1
      ⟨205, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_73 :
    m9sbb_00ba_odBoxOk 1
      ⟨209, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_74 :
    m9sbb_00ba_odBoxOk 1
      ⟨213, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_75 :
    m9sbb_00ba_odBoxOk 1
      ⟨217, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_76 :
    m9sbb_00ba_odBoxOk 1
      ⟨221, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_77 :
    m9sbb_00ba_odBoxOk 1
      ⟨225, 229, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_78 :
    m9sbb_00ba_odBoxOk 1
      ⟨229, 233, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_79 :
    m9sbb_00ba_odBoxOk 1
      ⟨233, 237, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_80 :
    m9sbb_00ba_odBoxOk 1
      ⟨237, 241, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_81 :
    m9sbb_00ba_odBoxOk 1
      ⟨241, 245, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_82 :
    m9sbb_00ba_odBoxOk 1
      ⟨245, 249, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_83 :
    m9sbb_00ba_odBoxOk 1
      ⟨249, 257, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_84 :
    m9sbb_00ba_odBoxOk 1
      ⟨257, 265, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_85 :
    m9sbb_00ba_odBoxOk 1
      ⟨265, 273, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_86 :
    m9sbb_00ba_odBoxOk 1
      ⟨273, 281, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_87 :
    m9sbb_00ba_odBoxOk 1
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_88 :
    m9sbb_00ba_odBoxOk 1
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_89 :
    m9sbb_00ba_odBoxOk 1
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_90 :
    m9sbb_00ba_odBoxOk 1
      ⟨305, 313, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_91 :
    m9sbb_00ba_odBoxOk 1
      ⟨313, 321, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_92 :
    m9sbb_00ba_odBoxOk 1
      ⟨321, 329, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_93 :
    m9sbb_00ba_odBoxOk 1
      ⟨329, 345, 16, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_94 :
    m9sbb_00ba_odBoxOk 1
      ⟨345, 361, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_95 :
    m9sbb_00ba_odBoxOk 1
      ⟨361, 377, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_96 :
    m9sbb_00ba_odBoxOk 1
      ⟨377, 393, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_97 :
    m9sbb_00ba_odBoxOk 1
      ⟨393, 409, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_98 :
    m9sbb_00ba_odBoxOk 1
      ⟨409, 425, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_99 :
    m9sbb_00ba_odBoxOk 1
      ⟨425, 441, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_100 :
    m9sbb_00ba_odBoxOk 1
      ⟨441, 457, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_101 :
    m9sbb_00ba_odBoxOk 1
      ⟨457, 473, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_102 :
    m9sbb_00ba_odBoxOk 1
      ⟨473, 489, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_103 :
    m9sbb_00ba_odBoxOk 1
      ⟨489, 521, 16, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_104 :
    m9sbb_00ba_odBoxOk 1
      ⟨521, 553, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_105 :
    m9sbb_00ba_odBoxOk 1
      ⟨553, 585, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_106 :
    m9sbb_00ba_odBoxOk 1
      ⟨585, 617, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_107 :
    m9sbb_00ba_odBoxOk 1
      ⟨617, 649, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_108 :
    m9sbb_00ba_odBoxOk 1
      ⟨649, 681, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_109 :
    m9sbb_00ba_odBoxOk 1
      ⟨681, 713, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_110 :
    m9sbb_00ba_odBoxOk 1
      ⟨1426, 1481, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_111 :
    m9sbb_00ba_odBoxOk 1
      ⟨1481, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 1
      48 1
      177 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 1
      48 1
      2 1 (m9sbb_00ba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_59 <|
  hr
private theorem m9sbb_00ba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 1
      48 1
      177 16 m9sbb_00ba_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od1_111 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sbb_00ba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 1
      48 1
      2 1 m9sbb_00ba_od1_boxes = true :=
  m9sbb_00ba_od1_ok_s0 <|
  m9sbb_00ba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
