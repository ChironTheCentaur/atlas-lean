/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbcbaCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5005, 0.5015] x [1.08859375, 1.0895]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm1Hi03bbbcba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi03bbbcba_ev4_0 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨80, 81, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_1 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨81, 82, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_2 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨82, 83, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_3 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨83, 85, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_4 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨85, 87, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_5 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨87, 88, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_6 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨88, 89, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_7 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨89, 90, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_8 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨90, 91, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_9 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨91, 92, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_10 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨92, 93, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_11 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨93, 94, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_12 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨94, 95, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_13 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨95, 96, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_14 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨96, 97, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_15 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨97, 98, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_16 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨98, 99, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_17 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨99, 100, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_18 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨100, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_19 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨101, 102, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_20 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨102, 103, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_21 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨103, 104, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_22 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨104, 105, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_23 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨105, 106, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_24 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨106, 107, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_25 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨107, 108, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_26 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨108, 109, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_27 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨109, 110, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_28 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨110, 111, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_29 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨111, 112, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_30 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨112, 113, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_31 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨113, 114, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_32 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨114, 115, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_33 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨115, 116, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_34 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨116, 117, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_35 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨117, 119, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_36 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨119, 121, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_37 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨121, 123, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_38 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨123, 125, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_39 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨125, 127, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_40 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨127, 129, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_41 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨129, 131, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_42 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨131, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_43 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨135, 139, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_44 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨139, 143, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_45 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨143, 147, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_46 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨147, 151, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_47 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨151, 155, 16, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_48 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨155, 159, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_49 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨159, 163, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_50 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨163, 171, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_51 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨171, 179, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_52 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨179, 187, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_53 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨187, 195, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_54 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨195, 203, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_55 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨203, 211, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_56 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨211, 219, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_57 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨219, 227, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_58 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨227, 243, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_59 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨243, 259, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_60 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨259, 275, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_61 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨275, 291, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_62 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨291, 307, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_63 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨307, 323, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_64 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨323, 339, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_65 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨339, 355, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_66 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨355, 371, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_67 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨371, 403, 16, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_68 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨403, 435, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_69 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨435, 467, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_70 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨467, 499, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_71 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨499, 531, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_72 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨531, 563, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_73 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨563, 595, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbcba_ev4_74 :
    lm1Hi03bbbcba_evBoxOk 4 ⟨595, 640, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi03bbbcba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbcba_m11 lm1Hi03bbbcba_m12 lm1Hi03bbbcba_m22
      lm1Hi03bbbcba_m11Col lm1Hi03bbbcba_m12Col lm1Hi03bbbcba_m22Col
      lm1Hi03bbbcba_hsI lm1Hi03bbbcba_hσI lm1Hi03bbbcba_heI
      4 40 1 5 1 lm1Hi03bbbcba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbcba_ev4_74 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
