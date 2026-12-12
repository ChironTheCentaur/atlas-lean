/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A09aCore

/-!
# Mixed Even Chunk 5 for `[0.515,0.516]x[1.245,1.2475]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m8a_09a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_09a_ev10_0 :
    m8a_09a_evBoxOk 10 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_1 :
    m8a_09a_evBoxOk 10 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_2 :
    m8a_09a_evBoxOk 10 ⟨89, 90, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_3 :
    m8a_09a_evBoxOk 10 ⟨90, 91, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_4 :
    m8a_09a_evBoxOk 10 ⟨91, 92, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_5 :
    m8a_09a_evBoxOk 10 ⟨92, 93, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_6 :
    m8a_09a_evBoxOk 10 ⟨93, 94, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_7 :
    m8a_09a_evBoxOk 10 ⟨94, 95, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_8 :
    m8a_09a_evBoxOk 10 ⟨95, 96, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_9 :
    m8a_09a_evBoxOk 10 ⟨96, 97, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_10 :
    m8a_09a_evBoxOk 10 ⟨97, 98, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_11 :
    m8a_09a_evBoxOk 10 ⟨98, 99, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_12 :
    m8a_09a_evBoxOk 10 ⟨99, 100, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_13 :
    m8a_09a_evBoxOk 10 ⟨100, 101, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_14 :
    m8a_09a_evBoxOk 10 ⟨101, 102, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_15 :
    m8a_09a_evBoxOk 10 ⟨102, 103, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_16 :
    m8a_09a_evBoxOk 10 ⟨103, 104, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_17 :
    m8a_09a_evBoxOk 10 ⟨104, 105, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_18 :
    m8a_09a_evBoxOk 10 ⟨105, 106, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_19 :
    m8a_09a_evBoxOk 10 ⟨106, 107, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_20 :
    m8a_09a_evBoxOk 10 ⟨107, 109, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_21 :
    m8a_09a_evBoxOk 10 ⟨109, 111, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_22 :
    m8a_09a_evBoxOk 10 ⟨111, 113, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_23 :
    m8a_09a_evBoxOk 10 ⟨113, 115, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_24 :
    m8a_09a_evBoxOk 10 ⟨115, 117, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_25 :
    m8a_09a_evBoxOk 10 ⟨117, 119, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_26 :
    m8a_09a_evBoxOk 10 ⟨119, 121, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_27 :
    m8a_09a_evBoxOk 10 ⟨121, 123, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_28 :
    m8a_09a_evBoxOk 10 ⟨123, 125, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_29 :
    m8a_09a_evBoxOk 10 ⟨125, 127, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_30 :
    m8a_09a_evBoxOk 10 ⟨127, 129, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_31 :
    m8a_09a_evBoxOk 10 ⟨129, 131, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_32 :
    m8a_09a_evBoxOk 10 ⟨131, 133, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_33 :
    m8a_09a_evBoxOk 10 ⟨133, 135, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_34 :
    m8a_09a_evBoxOk 10 ⟨135, 137, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_35 :
    m8a_09a_evBoxOk 10 ⟨137, 139, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_36 :
    m8a_09a_evBoxOk 10 ⟨139, 141, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_37 :
    m8a_09a_evBoxOk 10 ⟨141, 143, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_38 :
    m8a_09a_evBoxOk 10 ⟨143, 145, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_39 :
    m8a_09a_evBoxOk 10 ⟨145, 147, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_40 :
    m8a_09a_evBoxOk 10 ⟨147, 149, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_41 :
    m8a_09a_evBoxOk 10 ⟨149, 151, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_42 :
    m8a_09a_evBoxOk 10 ⟨151, 153, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_43 :
    m8a_09a_evBoxOk 10 ⟨153, 155, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_44 :
    m8a_09a_evBoxOk 10 ⟨155, 157, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_45 :
    m8a_09a_evBoxOk 10 ⟨157, 159, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_46 :
    m8a_09a_evBoxOk 10 ⟨159, 163, 8, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_47 :
    m8a_09a_evBoxOk 10 ⟨163, 167, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_48 :
    m8a_09a_evBoxOk 10 ⟨167, 171, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_49 :
    m8a_09a_evBoxOk 10 ⟨171, 175, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_50 :
    m8a_09a_evBoxOk 10 ⟨175, 179, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_51 :
    m8a_09a_evBoxOk 10 ⟨179, 183, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_52 :
    m8a_09a_evBoxOk 10 ⟨183, 187, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_53 :
    m8a_09a_evBoxOk 10 ⟨187, 191, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_54 :
    m8a_09a_evBoxOk 10 ⟨191, 195, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_55 :
    m8a_09a_evBoxOk 10 ⟨195, 199, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_56 :
    m8a_09a_evBoxOk 10 ⟨199, 203, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_57 :
    m8a_09a_evBoxOk 10 ⟨203, 207, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_58 :
    m8a_09a_evBoxOk 10 ⟨207, 211, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_59 :
    m8a_09a_evBoxOk 10 ⟨211, 215, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_60 :
    m8a_09a_evBoxOk 10 ⟨215, 219, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_61 :
    m8a_09a_evBoxOk 10 ⟨219, 223, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_62 :
    m8a_09a_evBoxOk 10 ⟨223, 227, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_63 :
    m8a_09a_evBoxOk 10 ⟨227, 231, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_64 :
    m8a_09a_evBoxOk 10 ⟨231, 235, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_65 :
    m8a_09a_evBoxOk 10 ⟨235, 243, 8, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_66 :
    m8a_09a_evBoxOk 10 ⟨243, 251, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_67 :
    m8a_09a_evBoxOk 10 ⟨251, 259, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_68 :
    m8a_09a_evBoxOk 10 ⟨259, 267, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_69 :
    m8a_09a_evBoxOk 10 ⟨267, 275, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_70 :
    m8a_09a_evBoxOk 10 ⟨275, 283, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_71 :
    m8a_09a_evBoxOk 10 ⟨283, 291, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_72 :
    m8a_09a_evBoxOk 10 ⟨291, 299, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_73 :
    m8a_09a_evBoxOk 10 ⟨299, 307, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_74 :
    m8a_09a_evBoxOk 10 ⟨307, 315, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_75 :
    m8a_09a_evBoxOk 10 ⟨315, 323, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_76 :
    m8a_09a_evBoxOk 10 ⟨323, 331, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_77 :
    m8a_09a_evBoxOk 10 ⟨331, 339, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_78 :
    m8a_09a_evBoxOk 10 ⟨339, 347, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_79 :
    m8a_09a_evBoxOk 10 ⟨347, 355, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_80 :
    m8a_09a_evBoxOk 10 ⟨355, 363, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_81 :
    m8a_09a_evBoxOk 10 ⟨363, 371, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_82 :
    m8a_09a_evBoxOk 10 ⟨371, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_09a_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_09a_m11 m8a_09a_m12 m8a_09a_m22
      m8a_09a_m11Col m8a_09a_m12Col m8a_09a_m22Col
      m8a_09a_hsI m8a_09a_hσI m8a_09a_heI
      10 48 1
      215 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_09a_m11 m8a_09a_m12 m8a_09a_m22
      m8a_09a_m11Col m8a_09a_m12Col m8a_09a_m22Col
      m8a_09a_hsI m8a_09a_hσI m8a_09a_heI
      10 48 1
      11 1 (m8a_09a_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_59 <|
  hr
private theorem m8a_09a_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_09a_m11 m8a_09a_m12 m8a_09a_m22
      m8a_09a_m11Col m8a_09a_m12Col m8a_09a_m22Col
      m8a_09a_hsI m8a_09a_hσI m8a_09a_heI
      10 48 1
      215 8 m8a_09a_ev10_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_09a_ev10_82 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8a_09a_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_09a_m11 m8a_09a_m12 m8a_09a_m22
      m8a_09a_m11Col m8a_09a_m12Col m8a_09a_m22Col
      m8a_09a_hsI m8a_09a_hσI m8a_09a_heI
      10 48 1
      11 1 m8a_09a_ev10_boxes = true :=
  m8a_09a_ev10_ok_s0 <|
  m8a_09a_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
