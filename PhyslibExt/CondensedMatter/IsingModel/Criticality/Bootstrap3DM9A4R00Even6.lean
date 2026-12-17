/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A4R00Core

/-!
# Mixed Even Chunk 6 for `[0.5165,0.517]x[1.36625,1.367813]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `m9a4r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a4r_00_ev12_0 :
    m9a4r_00_evBoxOk 12 ⟨104, 105, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_1 :
    m9a4r_00_evBoxOk 12 ⟨105, 106, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_2 :
    m9a4r_00_evBoxOk 12 ⟨106, 107, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_3 :
    m9a4r_00_evBoxOk 12 ⟨107, 108, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_4 :
    m9a4r_00_evBoxOk 12 ⟨108, 109, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_5 :
    m9a4r_00_evBoxOk 12 ⟨109, 110, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_6 :
    m9a4r_00_evBoxOk 12 ⟨110, 111, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_7 :
    m9a4r_00_evBoxOk 12 ⟨111, 112, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_8 :
    m9a4r_00_evBoxOk 12 ⟨112, 113, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_9 :
    m9a4r_00_evBoxOk 12 ⟨113, 114, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_10 :
    m9a4r_00_evBoxOk 12 ⟨114, 115, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_11 :
    m9a4r_00_evBoxOk 12 ⟨115, 116, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_12 :
    m9a4r_00_evBoxOk 12 ⟨116, 117, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_13 :
    m9a4r_00_evBoxOk 12 ⟨117, 118, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_14 :
    m9a4r_00_evBoxOk 12 ⟨118, 119, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_15 :
    m9a4r_00_evBoxOk 12 ⟨119, 121, 8, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_16 :
    m9a4r_00_evBoxOk 12 ⟨121, 123, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_17 :
    m9a4r_00_evBoxOk 12 ⟨123, 125, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_18 :
    m9a4r_00_evBoxOk 12 ⟨125, 127, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_19 :
    m9a4r_00_evBoxOk 12 ⟨127, 129, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_20 :
    m9a4r_00_evBoxOk 12 ⟨129, 131, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_21 :
    m9a4r_00_evBoxOk 12 ⟨131, 133, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_22 :
    m9a4r_00_evBoxOk 12 ⟨133, 135, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_23 :
    m9a4r_00_evBoxOk 12 ⟨135, 137, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_24 :
    m9a4r_00_evBoxOk 12 ⟨137, 139, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_25 :
    m9a4r_00_evBoxOk 12 ⟨139, 141, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_26 :
    m9a4r_00_evBoxOk 12 ⟨141, 143, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_27 :
    m9a4r_00_evBoxOk 12 ⟨143, 145, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_28 :
    m9a4r_00_evBoxOk 12 ⟨145, 147, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_29 :
    m9a4r_00_evBoxOk 12 ⟨147, 149, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_30 :
    m9a4r_00_evBoxOk 12 ⟨149, 151, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_31 :
    m9a4r_00_evBoxOk 12 ⟨151, 153, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_32 :
    m9a4r_00_evBoxOk 12 ⟨153, 155, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_33 :
    m9a4r_00_evBoxOk 12 ⟨155, 157, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_34 :
    m9a4r_00_evBoxOk 12 ⟨157, 159, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_35 :
    m9a4r_00_evBoxOk 12 ⟨159, 161, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_36 :
    m9a4r_00_evBoxOk 12 ⟨161, 163, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_37 :
    m9a4r_00_evBoxOk 12 ⟨163, 165, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_38 :
    m9a4r_00_evBoxOk 12 ⟨165, 167, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_39 :
    m9a4r_00_evBoxOk 12 ⟨167, 169, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_40 :
    m9a4r_00_evBoxOk 12 ⟨169, 171, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_41 :
    m9a4r_00_evBoxOk 12 ⟨171, 173, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_42 :
    m9a4r_00_evBoxOk 12 ⟨173, 175, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_43 :
    m9a4r_00_evBoxOk 12 ⟨175, 177, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_44 :
    m9a4r_00_evBoxOk 12 ⟨177, 179, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_45 :
    m9a4r_00_evBoxOk 12 ⟨179, 181, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_46 :
    m9a4r_00_evBoxOk 12 ⟨181, 183, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_47 :
    m9a4r_00_evBoxOk 12 ⟨183, 185, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_48 :
    m9a4r_00_evBoxOk 12 ⟨185, 187, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_49 :
    m9a4r_00_evBoxOk 12 ⟨187, 189, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_50 :
    m9a4r_00_evBoxOk 12 ⟨189, 191, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_51 :
    m9a4r_00_evBoxOk 12 ⟨191, 193, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_52 :
    m9a4r_00_evBoxOk 12 ⟨193, 195, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_53 :
    m9a4r_00_evBoxOk 12 ⟨195, 197, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_54 :
    m9a4r_00_evBoxOk 12 ⟨197, 199, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_55 :
    m9a4r_00_evBoxOk 12 ⟨199, 201, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_56 :
    m9a4r_00_evBoxOk 12 ⟨201, 203, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_57 :
    m9a4r_00_evBoxOk 12 ⟨203, 205, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_58 :
    m9a4r_00_evBoxOk 12 ⟨205, 207, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_59 :
    m9a4r_00_evBoxOk 12 ⟨207, 209, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_60 :
    m9a4r_00_evBoxOk 12 ⟨209, 211, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_61 :
    m9a4r_00_evBoxOk 12 ⟨211, 213, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_62 :
    m9a4r_00_evBoxOk 12 ⟨213, 215, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_63 :
    m9a4r_00_evBoxOk 12 ⟨215, 217, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_64 :
    m9a4r_00_evBoxOk 12 ⟨217, 221, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_65 :
    m9a4r_00_evBoxOk 12 ⟨221, 225, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_66 :
    m9a4r_00_evBoxOk 12 ⟨225, 229, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_67 :
    m9a4r_00_evBoxOk 12 ⟨229, 233, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_68 :
    m9a4r_00_evBoxOk 12 ⟨233, 237, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_69 :
    m9a4r_00_evBoxOk 12 ⟨237, 241, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_70 :
    m9a4r_00_evBoxOk 12 ⟨241, 245, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_71 :
    m9a4r_00_evBoxOk 12 ⟨245, 249, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_72 :
    m9a4r_00_evBoxOk 12 ⟨249, 253, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_73 :
    m9a4r_00_evBoxOk 12 ⟨253, 257, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_74 :
    m9a4r_00_evBoxOk 12 ⟨257, 261, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_75 :
    m9a4r_00_evBoxOk 12 ⟨261, 265, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_76 :
    m9a4r_00_evBoxOk 12 ⟨265, 269, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_77 :
    m9a4r_00_evBoxOk 12 ⟨269, 273, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_78 :
    m9a4r_00_evBoxOk 12 ⟨273, 277, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_79 :
    m9a4r_00_evBoxOk 12 ⟨277, 281, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_80 :
    m9a4r_00_evBoxOk 12 ⟨281, 285, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_81 :
    m9a4r_00_evBoxOk 12 ⟨285, 293, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_82 :
    m9a4r_00_evBoxOk 12 ⟨293, 301, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_83 :
    m9a4r_00_evBoxOk 12 ⟨301, 309, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_84 :
    m9a4r_00_evBoxOk 12 ⟨309, 317, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_85 :
    m9a4r_00_evBoxOk 12 ⟨317, 325, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_86 :
    m9a4r_00_evBoxOk 12 ⟨325, 333, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_87 :
    m9a4r_00_evBoxOk 12 ⟨333, 341, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_88 :
    m9a4r_00_evBoxOk 12 ⟨341, 349, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_89 :
    m9a4r_00_evBoxOk 12 ⟨349, 357, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_90 :
    m9a4r_00_evBoxOk 12 ⟨357, 365, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_91 :
    m9a4r_00_evBoxOk 12 ⟨365, 373, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_92 :
    m9a4r_00_evBoxOk 12 ⟨373, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9a4r_00_ev12_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      12 48 1
      209 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      12 48 1
      13 1 (m9a4r_00_ev12_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_59 <|
  hr
private theorem m9a4r_00_ev12_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      12 48 1
      209 8 m9a4r_00_ev12_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_ev12_92 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9a4r_00_ev12_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_m11 m9a4r_00_m12 m9a4r_00_m22
      m9a4r_00_m11Col m9a4r_00_m12Col m9a4r_00_m22Col
      m9a4r_00_hsI m9a4r_00_hσI m9a4r_00_heI
      12 48 1
      13 1 m9a4r_00_ev12_boxes = true :=
  m9a4r_00_ev12_ok_s0 <|
  m9a4r_00_ev12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
