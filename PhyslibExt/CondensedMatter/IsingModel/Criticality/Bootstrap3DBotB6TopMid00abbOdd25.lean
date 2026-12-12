/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00abbCore

/-!
# Mixed Odd Chunk 25 for `[0.517044,0.517088]x[1.399063,1.399125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [25..26]` for `b6tm_00abb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6tm_00abb_od25_0 :
    b6tm_00abb_odBoxOk 25
      ⟨208, 209, 8, 34, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_1 :
    b6tm_00abb_odBoxOk 25
      ⟨209, 210, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_2 :
    b6tm_00abb_odBoxOk 25
      ⟨210, 211, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_3 :
    b6tm_00abb_odBoxOk 25
      ⟨211, 212, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_4 :
    b6tm_00abb_odBoxOk 25
      ⟨212, 213, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_5 :
    b6tm_00abb_odBoxOk 25
      ⟨213, 214, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_6 :
    b6tm_00abb_odBoxOk 25
      ⟨214, 215, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_7 :
    b6tm_00abb_odBoxOk 25
      ⟨215, 216, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_8 :
    b6tm_00abb_odBoxOk 25
      ⟨216, 217, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_9 :
    b6tm_00abb_odBoxOk 25
      ⟨217, 218, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_10 :
    b6tm_00abb_odBoxOk 25
      ⟨218, 219, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_11 :
    b6tm_00abb_odBoxOk 25
      ⟨219, 220, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_12 :
    b6tm_00abb_odBoxOk 25
      ⟨220, 221, 8, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_13 :
    b6tm_00abb_odBoxOk 25
      ⟨221, 222, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_14 :
    b6tm_00abb_odBoxOk 25
      ⟨222, 223, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_15 :
    b6tm_00abb_odBoxOk 25
      ⟨223, 224, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_16 :
    b6tm_00abb_odBoxOk 25
      ⟨224, 225, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_17 :
    b6tm_00abb_odBoxOk 25
      ⟨225, 226, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_18 :
    b6tm_00abb_odBoxOk 25
      ⟨113, 114, 4, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_19 :
    b6tm_00abb_odBoxOk 25
      ⟨114, 115, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_20 :
    b6tm_00abb_odBoxOk 25
      ⟨115, 116, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_21 :
    b6tm_00abb_odBoxOk 25
      ⟨116, 117, 4, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_22 :
    b6tm_00abb_odBoxOk 25
      ⟨117, 118, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_23 :
    b6tm_00abb_odBoxOk 25
      ⟨118, 119, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_24 :
    b6tm_00abb_odBoxOk 25
      ⟨119, 120, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_25 :
    b6tm_00abb_odBoxOk 25
      ⟨120, 121, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_26 :
    b6tm_00abb_odBoxOk 25
      ⟨121, 122, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_27 :
    b6tm_00abb_odBoxOk 25
      ⟨122, 123, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_28 :
    b6tm_00abb_odBoxOk 25
      ⟨123, 124, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_29 :
    b6tm_00abb_odBoxOk 25
      ⟨124, 125, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_30 :
    b6tm_00abb_odBoxOk 25
      ⟨125, 126, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_31 :
    b6tm_00abb_odBoxOk 25
      ⟨126, 127, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_32 :
    b6tm_00abb_odBoxOk 25
      ⟨127, 128, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_33 :
    b6tm_00abb_odBoxOk 25
      ⟨128, 129, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_34 :
    b6tm_00abb_odBoxOk 25
      ⟨129, 130, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_35 :
    b6tm_00abb_odBoxOk 25
      ⟨130, 131, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_36 :
    b6tm_00abb_odBoxOk 25
      ⟨131, 132, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_37 :
    b6tm_00abb_odBoxOk 25
      ⟨132, 133, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_38 :
    b6tm_00abb_odBoxOk 25
      ⟨133, 134, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_39 :
    b6tm_00abb_odBoxOk 25
      ⟨134, 135, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_40 :
    b6tm_00abb_odBoxOk 25
      ⟨135, 137, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_41 :
    b6tm_00abb_odBoxOk 25
      ⟨137, 139, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_42 :
    b6tm_00abb_odBoxOk 25
      ⟨139, 141, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_43 :
    b6tm_00abb_odBoxOk 25
      ⟨141, 143, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_44 :
    b6tm_00abb_odBoxOk 25
      ⟨143, 145, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_45 :
    b6tm_00abb_odBoxOk 25
      ⟨145, 147, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_46 :
    b6tm_00abb_odBoxOk 25
      ⟨147, 149, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_47 :
    b6tm_00abb_odBoxOk 25
      ⟨149, 151, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_48 :
    b6tm_00abb_odBoxOk 25
      ⟨151, 153, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_49 :
    b6tm_00abb_odBoxOk 25
      ⟨153, 155, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_50 :
    b6tm_00abb_odBoxOk 25
      ⟨155, 157, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_51 :
    b6tm_00abb_odBoxOk 25
      ⟨157, 159, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_52 :
    b6tm_00abb_odBoxOk 25
      ⟨159, 161, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_53 :
    b6tm_00abb_odBoxOk 25
      ⟨161, 163, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_54 :
    b6tm_00abb_odBoxOk 25
      ⟨163, 165, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_55 :
    b6tm_00abb_odBoxOk 25
      ⟨165, 167, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_56 :
    b6tm_00abb_odBoxOk 25
      ⟨167, 169, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_57 :
    b6tm_00abb_odBoxOk 25
      ⟨169, 171, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_58 :
    b6tm_00abb_odBoxOk 25
      ⟨171, 173, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_59 :
    b6tm_00abb_odBoxOk 25
      ⟨173, 175, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_60 :
    b6tm_00abb_odBoxOk 25
      ⟨175, 177, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_61 :
    b6tm_00abb_odBoxOk 25
      ⟨177, 179, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_62 :
    b6tm_00abb_odBoxOk 25
      ⟨179, 181, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_63 :
    b6tm_00abb_odBoxOk 25
      ⟨181, 183, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_64 :
    b6tm_00abb_odBoxOk 25
      ⟨183, 185, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_65 :
    b6tm_00abb_odBoxOk 25
      ⟨185, 187, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_66 :
    b6tm_00abb_odBoxOk 25
      ⟨187, 189, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_67 :
    b6tm_00abb_odBoxOk 25
      ⟨189, 191, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_68 :
    b6tm_00abb_odBoxOk 25
      ⟨191, 193, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_69 :
    b6tm_00abb_odBoxOk 25
      ⟨193, 195, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_70 :
    b6tm_00abb_odBoxOk 25
      ⟨195, 197, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_71 :
    b6tm_00abb_odBoxOk 25
      ⟨197, 201, 4, 11, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_72 :
    b6tm_00abb_odBoxOk 25
      ⟨201, 205, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_73 :
    b6tm_00abb_odBoxOk 25
      ⟨205, 209, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_74 :
    b6tm_00abb_odBoxOk 25
      ⟨209, 213, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_75 :
    b6tm_00abb_odBoxOk 25
      ⟨213, 217, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_76 :
    b6tm_00abb_odBoxOk 25
      ⟨217, 221, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_77 :
    b6tm_00abb_odBoxOk 25
      ⟨221, 225, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_78 :
    b6tm_00abb_odBoxOk 25
      ⟨225, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_79 :
    b6tm_00abb_odBoxOk 25
      ⟨229, 233, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_80 :
    b6tm_00abb_odBoxOk 25
      ⟨466, 473, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_81 :
    b6tm_00abb_odBoxOk 25
      ⟨473, 480, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od25_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_pPos b6tm_00abb_pNeg b6tm_00abb_pPosCol b6tm_00abb_pNegCol
      82727 82734 223850 223860 160000 25
      60 1
      175 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_pPos b6tm_00abb_pNeg b6tm_00abb_pPosCol b6tm_00abb_pNegCol
      82727 82734 223850 223860 160000 25
      60 1
      26 1 (b6tm_00abb_od25_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_59 <|
  hr
private theorem b6tm_00abb_od25_ok_last :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_pPos b6tm_00abb_pNeg b6tm_00abb_pPosCol b6tm_00abb_pNegCol
      82727 82734 223850 223860 160000 25
      60 1
      175 4 b6tm_00abb_od25_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od25_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6tm_00abb_od25_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_pPos b6tm_00abb_pNeg b6tm_00abb_pPosCol b6tm_00abb_pNegCol
      82727 82734 223850 223860 160000 25
      60 1
      26 1 b6tm_00abb_od25_boxes = true :=
  b6tm_00abb_od25_ok_s0 <|
  b6tm_00abb_od25_ok_last

private theorem b6tm_00abb_od26_0 :
    b6tm_00abb_odBoxOk 26
      ⟨216, 217, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_1 :
    b6tm_00abb_odBoxOk 26
      ⟨217, 218, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_2 :
    b6tm_00abb_odBoxOk 26
      ⟨218, 219, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_3 :
    b6tm_00abb_odBoxOk 26
      ⟨219, 220, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_4 :
    b6tm_00abb_odBoxOk 26
      ⟨220, 221, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_5 :
    b6tm_00abb_odBoxOk 26
      ⟨221, 222, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_6 :
    b6tm_00abb_odBoxOk 26
      ⟨222, 223, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_7 :
    b6tm_00abb_odBoxOk 26
      ⟨223, 224, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_8 :
    b6tm_00abb_odBoxOk 26
      ⟨224, 225, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_9 :
    b6tm_00abb_odBoxOk 26
      ⟨225, 226, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_10 :
    b6tm_00abb_odBoxOk 26
      ⟨226, 227, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_11 :
    b6tm_00abb_odBoxOk 26
      ⟨227, 228, 8, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_12 :
    b6tm_00abb_odBoxOk 26
      ⟨228, 229, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_13 :
    b6tm_00abb_odBoxOk 26
      ⟨229, 230, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_14 :
    b6tm_00abb_odBoxOk 26
      ⟨230, 231, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_15 :
    b6tm_00abb_odBoxOk 26
      ⟨231, 232, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_16 :
    b6tm_00abb_odBoxOk 26
      ⟨232, 233, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_17 :
    b6tm_00abb_odBoxOk 26
      ⟨233, 234, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_18 :
    b6tm_00abb_odBoxOk 26
      ⟨234, 235, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_19 :
    b6tm_00abb_odBoxOk 26
      ⟨235, 236, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_20 :
    b6tm_00abb_odBoxOk 26
      ⟨236, 237, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_21 :
    b6tm_00abb_odBoxOk 26
      ⟨237, 238, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_22 :
    b6tm_00abb_odBoxOk 26
      ⟨238, 239, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_23 :
    b6tm_00abb_odBoxOk 26
      ⟨239, 241, 8, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_24 :
    b6tm_00abb_odBoxOk 26
      ⟨241, 243, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_25 :
    b6tm_00abb_odBoxOk 26
      ⟨243, 245, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_26 :
    b6tm_00abb_odBoxOk 26
      ⟨245, 247, 8, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_27 :
    b6tm_00abb_odBoxOk 26
      ⟨247, 249, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_28 :
    b6tm_00abb_odBoxOk 26
      ⟨249, 251, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_29 :
    b6tm_00abb_odBoxOk 26
      ⟨251, 253, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_30 :
    b6tm_00abb_odBoxOk 26
      ⟨253, 255, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_31 :
    b6tm_00abb_odBoxOk 26
      ⟨255, 257, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_32 :
    b6tm_00abb_odBoxOk 26
      ⟨257, 259, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_33 :
    b6tm_00abb_odBoxOk 26
      ⟨259, 261, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_34 :
    b6tm_00abb_odBoxOk 26
      ⟨261, 263, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_35 :
    b6tm_00abb_odBoxOk 26
      ⟨263, 265, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_36 :
    b6tm_00abb_odBoxOk 26
      ⟨265, 267, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_37 :
    b6tm_00abb_odBoxOk 26
      ⟨267, 269, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_38 :
    b6tm_00abb_odBoxOk 26
      ⟨269, 271, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_39 :
    b6tm_00abb_odBoxOk 26
      ⟨271, 273, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_40 :
    b6tm_00abb_odBoxOk 26
      ⟨273, 275, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_41 :
    b6tm_00abb_odBoxOk 26
      ⟨275, 277, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_42 :
    b6tm_00abb_odBoxOk 26
      ⟨277, 279, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_43 :
    b6tm_00abb_odBoxOk 26
      ⟨279, 281, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_44 :
    b6tm_00abb_odBoxOk 26
      ⟨281, 283, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_45 :
    b6tm_00abb_odBoxOk 26
      ⟨283, 285, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_46 :
    b6tm_00abb_odBoxOk 26
      ⟨285, 287, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_47 :
    b6tm_00abb_odBoxOk 26
      ⟨287, 289, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_48 :
    b6tm_00abb_odBoxOk 26
      ⟨289, 291, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_49 :
    b6tm_00abb_odBoxOk 26
      ⟨291, 293, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_50 :
    b6tm_00abb_odBoxOk 26
      ⟨293, 295, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_51 :
    b6tm_00abb_odBoxOk 26
      ⟨295, 297, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_52 :
    b6tm_00abb_odBoxOk 26
      ⟨297, 299, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_53 :
    b6tm_00abb_odBoxOk 26
      ⟨299, 301, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_54 :
    b6tm_00abb_odBoxOk 26
      ⟨301, 303, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_55 :
    b6tm_00abb_odBoxOk 26
      ⟨303, 305, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_56 :
    b6tm_00abb_odBoxOk 26
      ⟨305, 307, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_57 :
    b6tm_00abb_odBoxOk 26
      ⟨307, 309, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_58 :
    b6tm_00abb_odBoxOk 26
      ⟨309, 311, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_59 :
    b6tm_00abb_odBoxOk 26
      ⟨311, 313, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_60 :
    b6tm_00abb_odBoxOk 26
      ⟨313, 315, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_61 :
    b6tm_00abb_odBoxOk 26
      ⟨315, 317, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_62 :
    b6tm_00abb_odBoxOk 26
      ⟨317, 321, 8, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_63 :
    b6tm_00abb_odBoxOk 26
      ⟨321, 325, 8, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_64 :
    b6tm_00abb_odBoxOk 26
      ⟨325, 329, 8, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_65 :
    b6tm_00abb_odBoxOk 26
      ⟨329, 333, 8, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_66 :
    b6tm_00abb_odBoxOk 26
      ⟨333, 337, 8, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_67 :
    b6tm_00abb_odBoxOk 26
      ⟨337, 341, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_68 :
    b6tm_00abb_odBoxOk 26
      ⟨341, 345, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_69 :
    b6tm_00abb_odBoxOk 26
      ⟨345, 349, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_70 :
    b6tm_00abb_odBoxOk 26
      ⟨349, 353, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_71 :
    b6tm_00abb_odBoxOk 26
      ⟨353, 357, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_72 :
    b6tm_00abb_odBoxOk 26
      ⟨357, 361, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_73 :
    b6tm_00abb_odBoxOk 26
      ⟨361, 365, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_74 :
    b6tm_00abb_odBoxOk 26
      ⟨365, 369, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_75 :
    b6tm_00abb_odBoxOk 26
      ⟨369, 373, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_76 :
    b6tm_00abb_odBoxOk 26
      ⟨373, 377, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_77 :
    b6tm_00abb_odBoxOk 26
      ⟨377, 381, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_78 :
    b6tm_00abb_odBoxOk 26
      ⟨381, 385, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_79 :
    b6tm_00abb_odBoxOk 26
      ⟨385, 389, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_80 :
    b6tm_00abb_odBoxOk 26
      ⟨389, 393, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_81 :
    b6tm_00abb_odBoxOk 26
      ⟨393, 397, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_82 :
    b6tm_00abb_odBoxOk 26
      ⟨397, 401, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_83 :
    b6tm_00abb_odBoxOk 26
      ⟨401, 405, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_84 :
    b6tm_00abb_odBoxOk 26
      ⟨405, 409, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_85 :
    b6tm_00abb_odBoxOk 26
      ⟨409, 413, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_86 :
    b6tm_00abb_odBoxOk 26
      ⟨413, 417, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_87 :
    b6tm_00abb_odBoxOk 26
      ⟨417, 421, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_88 :
    b6tm_00abb_odBoxOk 26
      ⟨421, 425, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_89 :
    b6tm_00abb_odBoxOk 26
      ⟨425, 429, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_90 :
    b6tm_00abb_odBoxOk 26
      ⟨429, 433, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_91 :
    b6tm_00abb_odBoxOk 26
      ⟨433, 437, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_92 :
    b6tm_00abb_odBoxOk 26
      ⟨437, 441, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_93 :
    b6tm_00abb_odBoxOk 26
      ⟨441, 445, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_94 :
    b6tm_00abb_odBoxOk 26
      ⟨445, 449, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_95 :
    b6tm_00abb_odBoxOk 26
      ⟨449, 453, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_96 :
    b6tm_00abb_odBoxOk 26
      ⟨453, 457, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_97 :
    b6tm_00abb_odBoxOk 26
      ⟨457, 461, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_98 :
    b6tm_00abb_odBoxOk 26
      ⟨461, 465, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_99 :
    b6tm_00abb_odBoxOk 26
      ⟨465, 473, 8, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_100 :
    b6tm_00abb_odBoxOk 26
      ⟨473, 480, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00abb_od26_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_pPos b6tm_00abb_pNeg b6tm_00abb_pPosCol b6tm_00abb_pNegCol
      82727 82734 223850 223860 160000 26
      60 1
      313 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_pPos b6tm_00abb_pNeg b6tm_00abb_pPosCol b6tm_00abb_pNegCol
      82727 82734 223850 223860 160000 26
      60 1
      27 1 (b6tm_00abb_od26_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_59 <|
  hr
private theorem b6tm_00abb_od26_ok_last :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_pPos b6tm_00abb_pNeg b6tm_00abb_pPosCol b6tm_00abb_pNegCol
      82727 82734 223850 223860 160000 26
      60 1
      313 8 b6tm_00abb_od26_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00abb_od26_100 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6tm_00abb_od26_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00abb_pPos b6tm_00abb_pNeg b6tm_00abb_pPosCol b6tm_00abb_pNegCol
      82727 82734 223850 223860 160000 26
      60 1
      27 1 b6tm_00abb_od26_boxes = true :=
  b6tm_00abb_od26_ok_s0 <|
  b6tm_00abb_od26_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
