/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR05baCore

/-!
# Mixed Odd Chunk 8 for `[0.514625,0.515]x[1.375781,1.376484]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m7hbbr_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_05ba_od8_0 :
    m7hbbr_05ba_odBoxOk 8
      ⟨72, 73, 8, 39, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_1 :
    m7hbbr_05ba_odBoxOk 8
      ⟨73, 74, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_2 :
    m7hbbr_05ba_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_3 :
    m7hbbr_05ba_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_4 :
    m7hbbr_05ba_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_5 :
    m7hbbr_05ba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_6 :
    m7hbbr_05ba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_7 :
    m7hbbr_05ba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_8 :
    m7hbbr_05ba_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_9 :
    m7hbbr_05ba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_10 :
    m7hbbr_05ba_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_11 :
    m7hbbr_05ba_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_12 :
    m7hbbr_05ba_odBoxOk 8
      ⟨317, 318, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_13 :
    m7hbbr_05ba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_14 :
    m7hbbr_05ba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_15 :
    m7hbbr_05ba_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_16 :
    m7hbbr_05ba_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_17 :
    m7hbbr_05ba_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_18 :
    m7hbbr_05ba_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_19 :
    m7hbbr_05ba_odBoxOk 8
      ⟨648, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_20 :
    m7hbbr_05ba_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_21 :
    m7hbbr_05ba_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_22 :
    m7hbbr_05ba_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_23 :
    m7hbbr_05ba_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_24 :
    m7hbbr_05ba_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_25 :
    m7hbbr_05ba_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_26 :
    m7hbbr_05ba_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_27 :
    m7hbbr_05ba_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_28 :
    m7hbbr_05ba_odBoxOk 8
      ⟨657, 658, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_29 :
    m7hbbr_05ba_odBoxOk 8
      ⟨329, 330, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_30 :
    m7hbbr_05ba_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_31 :
    m7hbbr_05ba_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_32 :
    m7hbbr_05ba_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_33 :
    m7hbbr_05ba_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_34 :
    m7hbbr_05ba_odBoxOk 8
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_35 :
    m7hbbr_05ba_odBoxOk 8
      ⟨335, 336, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_36 :
    m7hbbr_05ba_odBoxOk 8
      ⟨168, 169, 16, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_37 :
    m7hbbr_05ba_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_38 :
    m7hbbr_05ba_odBoxOk 8
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_39 :
    m7hbbr_05ba_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_40 :
    m7hbbr_05ba_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_41 :
    m7hbbr_05ba_odBoxOk 8
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_42 :
    m7hbbr_05ba_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_43 :
    m7hbbr_05ba_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_44 :
    m7hbbr_05ba_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_45 :
    m7hbbr_05ba_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_46 :
    m7hbbr_05ba_odBoxOk 8
      ⟨89, 90, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_47 :
    m7hbbr_05ba_odBoxOk 8
      ⟨90, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_48 :
    m7hbbr_05ba_odBoxOk 8
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_49 :
    m7hbbr_05ba_odBoxOk 8
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_50 :
    m7hbbr_05ba_odBoxOk 8
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_51 :
    m7hbbr_05ba_odBoxOk 8
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_52 :
    m7hbbr_05ba_odBoxOk 8
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_53 :
    m7hbbr_05ba_odBoxOk 8
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_54 :
    m7hbbr_05ba_odBoxOk 8
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_55 :
    m7hbbr_05ba_odBoxOk 8
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_56 :
    m7hbbr_05ba_odBoxOk 8
      ⟨99, 100, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_57 :
    m7hbbr_05ba_odBoxOk 8
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_58 :
    m7hbbr_05ba_odBoxOk 8
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_59 :
    m7hbbr_05ba_odBoxOk 8
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_60 :
    m7hbbr_05ba_odBoxOk 8
      ⟨103, 104, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_61 :
    m7hbbr_05ba_odBoxOk 8
      ⟨52, 53, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_62 :
    m7hbbr_05ba_odBoxOk 8
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_63 :
    m7hbbr_05ba_odBoxOk 8
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_64 :
    m7hbbr_05ba_odBoxOk 8
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_65 :
    m7hbbr_05ba_odBoxOk 8
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_66 :
    m7hbbr_05ba_odBoxOk 8
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_67 :
    m7hbbr_05ba_odBoxOk 8
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_68 :
    m7hbbr_05ba_odBoxOk 8
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_69 :
    m7hbbr_05ba_odBoxOk 8
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_70 :
    m7hbbr_05ba_odBoxOk 8
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_71 :
    m7hbbr_05ba_odBoxOk 8
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_72 :
    m7hbbr_05ba_odBoxOk 8
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_73 :
    m7hbbr_05ba_odBoxOk 8
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_74 :
    m7hbbr_05ba_odBoxOk 8
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_75 :
    m7hbbr_05ba_odBoxOk 8
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_76 :
    m7hbbr_05ba_odBoxOk 8
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_77 :
    m7hbbr_05ba_odBoxOk 8
      ⟨34, 35, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_78 :
    m7hbbr_05ba_odBoxOk 8
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_79 :
    m7hbbr_05ba_odBoxOk 8
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_80 :
    m7hbbr_05ba_odBoxOk 8
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_81 :
    m7hbbr_05ba_odBoxOk 8
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_82 :
    m7hbbr_05ba_odBoxOk 8
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_83 :
    m7hbbr_05ba_odBoxOk 8
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_84 :
    m7hbbr_05ba_odBoxOk 8
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_85 :
    m7hbbr_05ba_odBoxOk 8
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_86 :
    m7hbbr_05ba_odBoxOk 8
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_87 :
    m7hbbr_05ba_odBoxOk 8
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_88 :
    m7hbbr_05ba_odBoxOk 8
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_89 :
    m7hbbr_05ba_odBoxOk 8
      ⟨46, 47, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_90 :
    m7hbbr_05ba_odBoxOk 8
      ⟨47, 48, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_91 :
    m7hbbr_05ba_odBoxOk 8
      ⟨24, 25, 1, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_92 :
    m7hbbr_05ba_odBoxOk 8
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_93 :
    m7hbbr_05ba_odBoxOk 8
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_94 :
    m7hbbr_05ba_odBoxOk 8
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_95 :
    m7hbbr_05ba_odBoxOk 8
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_96 :
    m7hbbr_05ba_odBoxOk 8
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_97 :
    m7hbbr_05ba_odBoxOk 8
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_98 :
    m7hbbr_05ba_odBoxOk 8
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_99 :
    m7hbbr_05ba_odBoxOk 8
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_100 :
    m7hbbr_05ba_odBoxOk 8
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_101 :
    m7hbbr_05ba_odBoxOk 8
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_102 :
    m7hbbr_05ba_odBoxOk 8
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_103 :
    m7hbbr_05ba_odBoxOk 8
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_104 :
    m7hbbr_05ba_odBoxOk 8
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_105 :
    m7hbbr_05ba_odBoxOk 8
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_106 :
    m7hbbr_05ba_odBoxOk 8
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_107 :
    m7hbbr_05ba_odBoxOk 8
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_108 :
    m7hbbr_05ba_odBoxOk 8
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_109 :
    m7hbbr_05ba_odBoxOk 8
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_05ba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 8
      48 1
      103 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 8
      48 1
      9 1 (m7hbbr_05ba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_59 <|
  hr
private theorem m7hbbr_05ba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 8
      48 1
      103 8 m7hbbr_05ba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_05ba_od8_109 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_05ba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_05ba_pPos m7hbbr_05ba_pNeg m7hbbr_05ba_pPosCol m7hbbr_05ba_pNegCol
      32936 32960 88050 88095 64000 8
      48 1
      9 1 m7hbbr_05ba_od8_boxes = true :=
  m7hbbr_05ba_od8_ok_s0 <|
  m7hbbr_05ba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
