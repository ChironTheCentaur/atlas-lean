/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A15bCore

/-!
# Mixed Even Chunk 3 for `[0.5105,0.512]x[1.215,1.22]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m5a_15b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_15b_ev6_0 :
    m5a_15b_evBoxOk 6 ⟨112, 113, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_1 :
    m5a_15b_evBoxOk 6 ⟨113, 114, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_2 :
    m5a_15b_evBoxOk 6 ⟨114, 115, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_3 :
    m5a_15b_evBoxOk 6 ⟨115, 116, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_4 :
    m5a_15b_evBoxOk 6 ⟨116, 117, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_5 :
    m5a_15b_evBoxOk 6 ⟨117, 118, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_6 :
    m5a_15b_evBoxOk 6 ⟨118, 119, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_7 :
    m5a_15b_evBoxOk 6 ⟨119, 120, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_8 :
    m5a_15b_evBoxOk 6 ⟨120, 121, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_9 :
    m5a_15b_evBoxOk 6 ⟨121, 122, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_10 :
    m5a_15b_evBoxOk 6 ⟨122, 123, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_11 :
    m5a_15b_evBoxOk 6 ⟨123, 124, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_12 :
    m5a_15b_evBoxOk 6 ⟨124, 125, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_13 :
    m5a_15b_evBoxOk 6 ⟨125, 126, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_14 :
    m5a_15b_evBoxOk 6 ⟨126, 127, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_15 :
    m5a_15b_evBoxOk 6 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_16 :
    m5a_15b_evBoxOk 6 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_17 :
    m5a_15b_evBoxOk 6 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_18 :
    m5a_15b_evBoxOk 6 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_19 :
    m5a_15b_evBoxOk 6 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_20 :
    m5a_15b_evBoxOk 6 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_21 :
    m5a_15b_evBoxOk 6 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_22 :
    m5a_15b_evBoxOk 6 ⟨134, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_23 :
    m5a_15b_evBoxOk 6 ⟨135, 136, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_24 :
    m5a_15b_evBoxOk 6 ⟨136, 137, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_25 :
    m5a_15b_evBoxOk 6 ⟨137, 138, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_26 :
    m5a_15b_evBoxOk 6 ⟨138, 139, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_27 :
    m5a_15b_evBoxOk 6 ⟨139, 140, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_28 :
    m5a_15b_evBoxOk 6 ⟨140, 141, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_29 :
    m5a_15b_evBoxOk 6 ⟨141, 142, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_30 :
    m5a_15b_evBoxOk 6 ⟨71, 72, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_31 :
    m5a_15b_evBoxOk 6 ⟨72, 73, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_32 :
    m5a_15b_evBoxOk 6 ⟨73, 74, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_33 :
    m5a_15b_evBoxOk 6 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_34 :
    m5a_15b_evBoxOk 6 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_35 :
    m5a_15b_evBoxOk 6 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_36 :
    m5a_15b_evBoxOk 6 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_37 :
    m5a_15b_evBoxOk 6 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_38 :
    m5a_15b_evBoxOk 6 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_39 :
    m5a_15b_evBoxOk 6 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_40 :
    m5a_15b_evBoxOk 6 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_41 :
    m5a_15b_evBoxOk 6 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_42 :
    m5a_15b_evBoxOk 6 ⟨83, 85, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_43 :
    m5a_15b_evBoxOk 6 ⟨85, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_44 :
    m5a_15b_evBoxOk 6 ⟨87, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_45 :
    m5a_15b_evBoxOk 6 ⟨89, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_46 :
    m5a_15b_evBoxOk 6 ⟨91, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_47 :
    m5a_15b_evBoxOk 6 ⟨93, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_48 :
    m5a_15b_evBoxOk 6 ⟨95, 97, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_49 :
    m5a_15b_evBoxOk 6 ⟨97, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_50 :
    m5a_15b_evBoxOk 6 ⟨99, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_51 :
    m5a_15b_evBoxOk 6 ⟨101, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_52 :
    m5a_15b_evBoxOk 6 ⟨103, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_53 :
    m5a_15b_evBoxOk 6 ⟨105, 107, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_54 :
    m5a_15b_evBoxOk 6 ⟨107, 109, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_55 :
    m5a_15b_evBoxOk 6 ⟨109, 111, 8, 14, 5, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_56 :
    m5a_15b_evBoxOk 6 ⟨111, 115, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_57 :
    m5a_15b_evBoxOk 6 ⟨115, 119, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_58 :
    m5a_15b_evBoxOk 6 ⟨119, 123, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_59 :
    m5a_15b_evBoxOk 6 ⟨123, 127, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_60 :
    m5a_15b_evBoxOk 6 ⟨127, 131, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_61 :
    m5a_15b_evBoxOk 6 ⟨131, 135, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_62 :
    m5a_15b_evBoxOk 6 ⟨135, 139, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_63 :
    m5a_15b_evBoxOk 6 ⟨139, 143, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_64 :
    m5a_15b_evBoxOk 6 ⟨143, 147, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_65 :
    m5a_15b_evBoxOk 6 ⟨147, 151, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_66 :
    m5a_15b_evBoxOk 6 ⟨151, 155, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_67 :
    m5a_15b_evBoxOk 6 ⟨155, 159, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_68 :
    m5a_15b_evBoxOk 6 ⟨159, 163, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_69 :
    m5a_15b_evBoxOk 6 ⟨163, 167, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_70 :
    m5a_15b_evBoxOk 6 ⟨167, 171, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_71 :
    m5a_15b_evBoxOk 6 ⟨171, 179, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_72 :
    m5a_15b_evBoxOk 6 ⟨179, 187, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_73 :
    m5a_15b_evBoxOk 6 ⟨187, 195, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_74 :
    m5a_15b_evBoxOk 6 ⟨195, 203, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_75 :
    m5a_15b_evBoxOk 6 ⟨203, 211, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_76 :
    m5a_15b_evBoxOk 6 ⟨211, 219, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_77 :
    m5a_15b_evBoxOk 6 ⟨219, 227, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_78 :
    m5a_15b_evBoxOk 6 ⟨227, 235, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_79 :
    m5a_15b_evBoxOk 6 ⟨235, 243, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_80 :
    m5a_15b_evBoxOk 6 ⟨243, 251, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_81 :
    m5a_15b_evBoxOk 6 ⟨251, 259, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_82 :
    m5a_15b_evBoxOk 6 ⟨259, 267, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_83 :
    m5a_15b_evBoxOk 6 ⟨267, 275, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_84 :
    m5a_15b_evBoxOk 6 ⟨275, 283, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_85 :
    m5a_15b_evBoxOk 6 ⟨283, 291, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_86 :
    m5a_15b_evBoxOk 6 ⟨291, 299, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_87 :
    m5a_15b_evBoxOk 6 ⟨299, 315, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_88 :
    m5a_15b_evBoxOk 6 ⟨315, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_15b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_15b_m11 m5a_15b_m12 m5a_15b_m22
      m5a_15b_m11Col m5a_15b_m12Col m5a_15b_m22Col
      m5a_15b_hsI m5a_15b_hσI m5a_15b_heI
      6 40 1
      127 8 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_15b_m11 m5a_15b_m12 m5a_15b_m22
      m5a_15b_m11Col m5a_15b_m12Col m5a_15b_m22Col
      m5a_15b_hsI m5a_15b_hσI m5a_15b_heI
      6 40 1
      7 1 (m5a_15b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_59 <|
  hr
private theorem m5a_15b_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_15b_m11 m5a_15b_m12 m5a_15b_m22
      m5a_15b_m11Col m5a_15b_m12Col m5a_15b_m22Col
      m5a_15b_hsI m5a_15b_hσI m5a_15b_heI
      6 40 1
      127 8 m5a_15b_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15b_ev6_88 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_15b_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_15b_m11 m5a_15b_m12 m5a_15b_m22
      m5a_15b_m11Col m5a_15b_m12Col m5a_15b_m22Col
      m5a_15b_hsI m5a_15b_hσI m5a_15b_heI
      6 40 1
      7 1 m5a_15b_ev6_boxes = true :=
  m5a_15b_ev6_ok_s0 <|
  m5a_15b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
