/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo00Core

/-!
# Mixed Even Chunk 2 for `[0.506,0.507]x[1.15,1.1575]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m4lo_00` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_00_ev4_0 :
    m4lo_00_evBoxOk 4 ⟨320, 321, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_1 :
    m4lo_00_evBoxOk 4 ⟨321, 323, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_2 :
    m4lo_00_evBoxOk 4 ⟨323, 325, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_3 :
    m4lo_00_evBoxOk 4 ⟨325, 326, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_4 :
    m4lo_00_evBoxOk 4 ⟨326, 327, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_5 :
    m4lo_00_evBoxOk 4 ⟨327, 328, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_6 :
    m4lo_00_evBoxOk 4 ⟨328, 329, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_7 :
    m4lo_00_evBoxOk 4 ⟨329, 330, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_8 :
    m4lo_00_evBoxOk 4 ⟨330, 331, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_9 :
    m4lo_00_evBoxOk 4 ⟨331, 332, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_10 :
    m4lo_00_evBoxOk 4 ⟨332, 333, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_11 :
    m4lo_00_evBoxOk 4 ⟨333, 334, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_12 :
    m4lo_00_evBoxOk 4 ⟨167, 168, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_13 :
    m4lo_00_evBoxOk 4 ⟨168, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_14 :
    m4lo_00_evBoxOk 4 ⟨169, 170, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_15 :
    m4lo_00_evBoxOk 4 ⟨170, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_16 :
    m4lo_00_evBoxOk 4 ⟨171, 172, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_17 :
    m4lo_00_evBoxOk 4 ⟨172, 173, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_18 :
    m4lo_00_evBoxOk 4 ⟨173, 174, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_19 :
    m4lo_00_evBoxOk 4 ⟨87, 88, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_20 :
    m4lo_00_evBoxOk 4 ⟨88, 89, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_21 :
    m4lo_00_evBoxOk 4 ⟨89, 90, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_22 :
    m4lo_00_evBoxOk 4 ⟨90, 91, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_23 :
    m4lo_00_evBoxOk 4 ⟨91, 92, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_24 :
    m4lo_00_evBoxOk 4 ⟨92, 93, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_25 :
    m4lo_00_evBoxOk 4 ⟨93, 94, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_26 :
    m4lo_00_evBoxOk 4 ⟨94, 95, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_27 :
    m4lo_00_evBoxOk 4 ⟨95, 96, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_28 :
    m4lo_00_evBoxOk 4 ⟨96, 97, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_29 :
    m4lo_00_evBoxOk 4 ⟨97, 98, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_30 :
    m4lo_00_evBoxOk 4 ⟨98, 99, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_31 :
    m4lo_00_evBoxOk 4 ⟨99, 100, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_32 :
    m4lo_00_evBoxOk 4 ⟨100, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_33 :
    m4lo_00_evBoxOk 4 ⟨101, 102, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_34 :
    m4lo_00_evBoxOk 4 ⟨102, 103, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_35 :
    m4lo_00_evBoxOk 4 ⟨103, 104, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_36 :
    m4lo_00_evBoxOk 4 ⟨104, 105, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_37 :
    m4lo_00_evBoxOk 4 ⟨105, 106, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_38 :
    m4lo_00_evBoxOk 4 ⟨106, 107, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_39 :
    m4lo_00_evBoxOk 4 ⟨107, 108, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_40 :
    m4lo_00_evBoxOk 4 ⟨108, 109, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_41 :
    m4lo_00_evBoxOk 4 ⟨109, 110, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_42 :
    m4lo_00_evBoxOk 4 ⟨110, 111, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_43 :
    m4lo_00_evBoxOk 4 ⟨111, 112, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_44 :
    m4lo_00_evBoxOk 4 ⟨112, 113, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_45 :
    m4lo_00_evBoxOk 4 ⟨113, 114, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_46 :
    m4lo_00_evBoxOk 4 ⟨114, 115, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_47 :
    m4lo_00_evBoxOk 4 ⟨115, 116, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_48 :
    m4lo_00_evBoxOk 4 ⟨116, 117, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_49 :
    m4lo_00_evBoxOk 4 ⟨117, 118, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_50 :
    m4lo_00_evBoxOk 4 ⟨118, 119, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_51 :
    m4lo_00_evBoxOk 4 ⟨119, 120, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_52 :
    m4lo_00_evBoxOk 4 ⟨60, 61, 8, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_53 :
    m4lo_00_evBoxOk 4 ⟨61, 62, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_54 :
    m4lo_00_evBoxOk 4 ⟨62, 63, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_55 :
    m4lo_00_evBoxOk 4 ⟨63, 64, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_56 :
    m4lo_00_evBoxOk 4 ⟨64, 65, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_57 :
    m4lo_00_evBoxOk 4 ⟨65, 66, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_58 :
    m4lo_00_evBoxOk 4 ⟨66, 67, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_59 :
    m4lo_00_evBoxOk 4 ⟨67, 68, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_60 :
    m4lo_00_evBoxOk 4 ⟨68, 69, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_61 :
    m4lo_00_evBoxOk 4 ⟨69, 70, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_62 :
    m4lo_00_evBoxOk 4 ⟨70, 71, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_63 :
    m4lo_00_evBoxOk 4 ⟨71, 72, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_64 :
    m4lo_00_evBoxOk 4 ⟨72, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_65 :
    m4lo_00_evBoxOk 4 ⟨73, 74, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_66 :
    m4lo_00_evBoxOk 4 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_67 :
    m4lo_00_evBoxOk 4 ⟨75, 77, 8, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_68 :
    m4lo_00_evBoxOk 4 ⟨77, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_69 :
    m4lo_00_evBoxOk 4 ⟨79, 81, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_70 :
    m4lo_00_evBoxOk 4 ⟨81, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_71 :
    m4lo_00_evBoxOk 4 ⟨83, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_72 :
    m4lo_00_evBoxOk 4 ⟨85, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_73 :
    m4lo_00_evBoxOk 4 ⟨87, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_74 :
    m4lo_00_evBoxOk 4 ⟨89, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_75 :
    m4lo_00_evBoxOk 4 ⟨91, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_76 :
    m4lo_00_evBoxOk 4 ⟨93, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_77 :
    m4lo_00_evBoxOk 4 ⟨95, 97, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_78 :
    m4lo_00_evBoxOk 4 ⟨97, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_79 :
    m4lo_00_evBoxOk 4 ⟨99, 101, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_80 :
    m4lo_00_evBoxOk 4 ⟨101, 103, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_81 :
    m4lo_00_evBoxOk 4 ⟨103, 107, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_82 :
    m4lo_00_evBoxOk 4 ⟨107, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_83 :
    m4lo_00_evBoxOk 4 ⟨111, 115, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_84 :
    m4lo_00_evBoxOk 4 ⟨115, 119, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_85 :
    m4lo_00_evBoxOk 4 ⟨119, 123, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_86 :
    m4lo_00_evBoxOk 4 ⟨123, 127, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_87 :
    m4lo_00_evBoxOk 4 ⟨127, 131, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_88 :
    m4lo_00_evBoxOk 4 ⟨131, 135, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_89 :
    m4lo_00_evBoxOk 4 ⟨135, 139, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_90 :
    m4lo_00_evBoxOk 4 ⟨139, 143, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_91 :
    m4lo_00_evBoxOk 4 ⟨143, 147, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_92 :
    m4lo_00_evBoxOk 4 ⟨147, 151, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_93 :
    m4lo_00_evBoxOk 4 ⟨151, 155, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_94 :
    m4lo_00_evBoxOk 4 ⟨155, 159, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_95 :
    m4lo_00_evBoxOk 4 ⟨159, 163, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_96 :
    m4lo_00_evBoxOk 4 ⟨163, 171, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_97 :
    m4lo_00_evBoxOk 4 ⟨171, 179, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_98 :
    m4lo_00_evBoxOk 4 ⟨179, 187, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_99 :
    m4lo_00_evBoxOk 4 ⟨187, 195, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_100 :
    m4lo_00_evBoxOk 4 ⟨195, 203, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_101 :
    m4lo_00_evBoxOk 4 ⟨203, 211, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_102 :
    m4lo_00_evBoxOk 4 ⟨211, 219, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_103 :
    m4lo_00_evBoxOk 4 ⟨219, 227, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_104 :
    m4lo_00_evBoxOk 4 ⟨227, 235, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_105 :
    m4lo_00_evBoxOk 4 ⟨235, 243, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_106 :
    m4lo_00_evBoxOk 4 ⟨243, 251, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_107 :
    m4lo_00_evBoxOk 4 ⟨251, 259, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_108 :
    m4lo_00_evBoxOk 4 ⟨259, 267, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_109 :
    m4lo_00_evBoxOk 4 ⟨267, 275, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_110 :
    m4lo_00_evBoxOk 4 ⟨275, 283, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_111 :
    m4lo_00_evBoxOk 4 ⟨283, 291, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_112 :
    m4lo_00_evBoxOk 4 ⟨291, 299, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_113 :
    m4lo_00_evBoxOk 4 ⟨299, 315, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_114 :
    m4lo_00_evBoxOk 4 ⟨315, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4lo_00_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_00_m11 m4lo_00_m12 m4lo_00_m22
      m4lo_00_m11Col m4lo_00_m12Col m4lo_00_m22Col
      m4lo_00_hsI m4lo_00_hσI m4lo_00_heI
      4 40 1
      68 8 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_00_m11 m4lo_00_m12 m4lo_00_m22
      m4lo_00_m11Col m4lo_00_m12Col m4lo_00_m22Col
      m4lo_00_hsI m4lo_00_hσI m4lo_00_heI
      4 40 1
      5 1 (m4lo_00_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_59 <|
  hr
private theorem m4lo_00_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_00_m11 m4lo_00_m12 m4lo_00_m22
      m4lo_00_m11Col m4lo_00_m12Col m4lo_00_m22Col
      m4lo_00_hsI m4lo_00_hσI m4lo_00_heI
      4 40 1
      68 8 m4lo_00_ev4_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_00_ev4_114 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4lo_00_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_00_m11 m4lo_00_m12 m4lo_00_m22
      m4lo_00_m11Col m4lo_00_m12Col m4lo_00_m22Col
      m4lo_00_hsI m4lo_00_hσI m4lo_00_heI
      4 40 1
      5 1 m4lo_00_ev4_boxes = true :=
  m4lo_00_ev4_ok_s0 <|
  m4lo_00_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
